import Lean

/-! Shared helpers: environment loading, parsing loop, positions and source text. -/

namespace LeanExtract

open Lean Parser

/-- Load an environment with Lean core plus the compatibility syntax shims. -/
def loadBaseEnv (sysroot : System.FilePath) (extraPaths : List System.FilePath) : IO Environment := do
  initSearchPath sysroot extraPaths
  importModules #[{ module := `Lean }, { module := `LeanExtract.Compat }] {} (loadExts := true)

/-- Location of the extractor's own `.olean` files, relative to the executable. -/
def ownLibDir : IO System.FilePath := do
  let app ← IO.appPath
  -- <pkg>/.lake/build/bin/lean-extract  ==>  <pkg>/.lake/build/lib/lean
  match app.parent >>= (·.parent) with
  | some build => return build / "lib" / "lean"
  | none => throw <| IO.userError "cannot locate extractor build directory"

structure Src where
  input : String
  fileMap : FileMap

def Src.line (src : Src) (pos : String.Pos.Raw) : Nat := (src.fileMap.toPosition pos).line
def Src.col (src : Src) (pos : String.Pos.Raw) : Nat := (src.fileMap.toPosition pos).column

def Src.startLine? (src : Src) (stx : Syntax) : Option Nat := (stx.getPos? (canonicalOnly := false)).map src.line
def Src.endLine? (src : Src) (stx : Syntax) : Option Nat := (stx.getTailPos? (canonicalOnly := false)).map src.line

/-- Original source text of a syntax node (without surrounding whitespace/comments). -/
def Src.text (src : Src) (stx : Syntax) : String :=
  match stx.getPos? (canonicalOnly := false), stx.getTailPos? (canonicalOnly := false) with
  | some b, some e => String.Pos.Raw.extract src.input b e
  | _, _ => ""

/-- Text of an array of syntax nodes, from the first start position to the last end position. -/
def Src.textSpan (src : Src) (stxs : Array Syntax) : String :=
  let starts := stxs.filterMap (·.getPos? (canonicalOnly := false))
  let ends := stxs.filterMap (·.getTailPos? (canonicalOnly := false))
  match starts[0]?, ends.back? with
  | some b, some e => String.Pos.Raw.extract src.input b e
  | _, _ => ""

def kindStr (k : SyntaxNodeKind) : String := k.toString (escape := false)

/-- Debug printer for syntax trees. -/
partial def dumpSyntax (src : Src) (stx : Syntax) (indent : Nat := 0) : String :=
  let pad := "".pushn ' ' indent
  match stx with
  | .missing => pad ++ "<missing>\n"
  | .atom _ v => pad ++ s!"atom {repr v}\n"
  | .ident _ _ v _ => pad ++ s!"ident {v}\n"
  | .node _ k args =>
    let ln := (src.startLine? stx).map toString |>.getD "?"
    let head := pad ++ s!"{kindStr k} @{ln}\n"
    args.foldl (fun acc a => acc ++ dumpSyntax src a (indent + 2)) head

end LeanExtract
