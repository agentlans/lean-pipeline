import LeanExtract.Extract

/-!
# Driver

`lean-extract extract --sysroot S --root R --files-from F`
  parses every listed file (paths relative to `R`) and prints one JSON object per file.

`lean-extract names --sysroot S`
  prints the names of all constants known to Lean core (used for name resolution).

`lean-extract dump --sysroot S FILE`
  prints the raw syntax tree of a file (debugging aid).

Files are never elaborated. The only commands that are executed are the repository's own
syntax extensions (`notation`, `syntax`, `macro`, ...) together with the scoping commands
around them, so that later commands using that notation can be parsed. If such a command
cannot be executed (e.g. it depends on code from an unbuilt dependency), a warning is
recorded and parsing continues.
-/

namespace LeanExtract
open Lean Parser Elab

def extCommandKinds : List SyntaxNodeKind :=
  [`Lean.Parser.Command.syntax, `Lean.Parser.Command.syntaxAbbrev, `Lean.Parser.Command.syntaxCat,
   `Lean.Parser.Command.notation, `Lean.Parser.Command.mixfix, `Lean.Parser.Command.macro,
   `Lean.Parser.Command.macro_rules, `Lean.Parser.Command.elab, `Lean.Parser.Command.elab_rules,
   `Lean.Parser.Command.binderPredicate, `Lean.Parser.Command.notationItem]

def scopeCommandKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
   ``Lean.Parser.Command.open, ``Lean.Parser.Command.set_option]

def declCommandKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.declaration, `LeanExtract.Compat.lemmaCmd, `LeanExtract.Compat.irreducibleDef]

partial def isExtCommand (cmd : Syntax) : Bool :=
  extCommandKinds.contains cmd.getKind ||
  (cmd.getKind == ``Lean.Parser.Command.in && isExtCommand cmd[2])

def isLocalCommand (cmd : Syntax) : Bool :=
  (findKind? cmd ``Lean.Parser.Term.local).isSome

/-! ## Scopes (tracked syntactically, for name resolution in Python) -/

structure ScopeEntry where
  kind : String           -- "namespace" | "section" | "in"
  header : Name
  ns : Name
  opens : Array Name
  vars : Array Json
  deriving Inhabited

def currentScope (scopes : Array ScopeEntry) : ScopeInfo :=
  let top := scopes.back!
  { ns := top.ns, opens := top.opens, vars := scopes.foldl (fun acc s => acc ++ s.vars) #[] }

def openedNamespaces (openCmd : Syntax) : Array Name := Id.run do
  let mut out := #[]
  for d in openCmd.getArgs.extract 1 openCmd.getNumArgs do
    let k := d.getKind
    if k == ``Lean.Parser.Command.openSimple || k == ``Lean.Parser.Command.openScoped then
      out := out ++ (collectIdents d).map (·.getId)
    else if d[0].isIdent then
      out := out.push d[0].getId
  return out

/-! ## Command elaboration (syntax extensions only) -/

def runCmd (inputCtx : InputContext) (s : Command.State) (stx : Syntax) :
    IO (Command.State × Option String) := do
  let ctx : Command.Context :=
    { fileName := inputCtx.fileName, fileMap := inputCtx.fileMap, snap? := none, cancelTk? := none }
  -- notation may mention constants that only exist after elaboration, which we never do
  let s := { s with messages := {}, scopes := s.scopes.map fun sc =>
    { sc with opts := sc.opts.setBool `quotPrecheck false } }
  match ← ((Command.elabCommandTopLevel stx).run ctx |>.run s).toBaseIO with
  | .ok ((), s') =>
    let errs := s'.messages.toList.filter (·.severity == .error)
    if errs.isEmpty then return (s', none)
    let msg ← errs.head!.data.toString
    return (s', some msg)
  | .error e => return (s, some (← e.toMessageData.toString))

/-- Remove attribute blocks (e.g. `@[inherit_doc]`, which needs the referenced constant to
exist) — they do not influence parsing. -/
partial def stripAttributes : Syntax → Syntax
  | .node info k args =>
    let args := args.map fun a =>
      if a.getKind == nullKind && a.getNumArgs == 1 && a[0].getKind == ``Lean.Parser.Term.attributes then
        mkNullNode #[]
      else stripAttributes a
    .node info k args
  | stx => stx

/-- Elaborate a syntax-extension command, retrying without attributes on failure. -/
def runExtCmd (inputCtx : InputContext) (s : Command.State) (stx : Syntax) :
    IO (Command.State × Option String) := do
  let (s1, err?) ← runCmd inputCtx s stx
  match err? with
  | none => return (s1, none)
  | some e =>
    let stx' := stripAttributes stx
    if stx' == stx then return (s1, some e)
    let (s2, err2?) ← runCmd inputCtx s stx'
    match err2? with
    | none => return (s2, none)
    | some _ => return (s1, some e)

/-! ## Per-file processing -/

structure FileResult where
  json : Json
  extCmds : Array Syntax  -- syntax-extension commands (plus scoping) to replay in importers
  env : Environment

structure FState where
  scopes : Array ScopeEntry
  cmdState : Command.State
  decls : Array Json := #[]
  aux : Array Json := #[]
  warnings : Array Json := #[]
  extCmds : Array Syntax := #[]
  hasExt : Bool := false
  lastDecl? : Option Nat := none   -- index of the last declaration, while no other command followed

def warning (kind : String) (line col : Nat) (msg : String) : Json :=
  Json.mkObj [("kind", kind), ("line", line), ("col", col), ("message", msg)]

abbrev FM := StateT FState IO

def pushScope (kind : String) (header : Name) : FM Unit := do
  let scopes := (← get).scopes
  let top := scopes.back!
  let ns := if kind == "namespace" then top.ns ++ header else top.ns
  modify fun s => { s with scopes := s.scopes.push { kind, header, ns, opens := top.opens, vars := #[] } }

def popScopes (n : Nat) : FM Unit := do
  for _ in [0:n] do
    modify fun s => if s.scopes.size > 1 then { s with scopes := s.scopes.pop } else s

def addOpens (ns : Array Name) : FM Unit :=
  modify fun s =>
    let top := s.scopes.back!
    { s with scopes := s.scopes.set! (s.scopes.size - 1) { top with opens := top.opens ++ ns } }

def addVars (vs : Array Json) : FM Unit :=
  modify fun s =>
    let top := s.scopes.back!
    { s with scopes := s.scopes.set! (s.scopes.size - 1) { top with vars := top.vars ++ vs } }

partial def processCommand (inputCtx : InputContext) (src : Src) (cmd : Syntax)
    (parseError? : Option String) : FM Unit := do
  let k := cmd.getKind
  -- 1. keep the parser environment in sync with syntax extensions / scopes
  if isExtCommand cmd || scopeCommandKinds.contains k then
    let (cs, err?) ← runExtCmd inputCtx (← get).cmdState cmd
    modify fun s => { s with cmdState := cs }
    if isExtCommand cmd then
      match err? with
      | some e =>
        let ln := (src.startLine? cmd).getD 0
        modify fun s => { s with warnings := s.warnings.push (warning "syntax_extension" ln 0
          s!"could not interpret syntax extension (later uses may fail to parse): {e}") }
      | none =>
        unless isLocalCommand cmd do
          modify fun s => { s with extCmds := s.extCmds.push (stripAttributes cmd), hasExt := true }
    else
      modify fun s => { s with extCmds := s.extCmds.push cmd }
  -- 2. syntactic bookkeeping and extraction
  if k == ``Lean.Parser.Command.namespace then
    for c in cmd[1].getId.components do pushScope "namespace" c
  else if k == ``Lean.Parser.Command.section then
    let comps := if cmd[2].getNumArgs > 0 then cmd[2][0].getId.components else []
    if comps.isEmpty then pushScope "section" .anonymous
    else for c in comps do pushScope "section" c
  else if k == ``Lean.Parser.Command.end then
    let n := if cmd[1].getNumArgs > 0 then cmd[1][0].getId.components.length else 1
    popScopes (max n 1)
  else if k == ``Lean.Parser.Command.open then
    addOpens (openedNamespaces cmd)
  else if k == ``Lean.Parser.Command.variable then
    addVars (cmd[1].getArgs.map (binderJson src))
  else if k == ``Lean.Parser.Command.in then
    -- `open Foo in` / `set_option o v in`: effects are confined to the next command
    let savedScopes := (← get).cmdState.scopes
    pushScope "in" .anonymous
    processCommand inputCtx src cmd[0] none
    processCommand inputCtx src cmd[2] parseError?
    popScopes 1
    modify fun s => { s with cmdState := { s.cmdState with scopes := savedScopes } }
  else if k == ``Lean.Parser.Command.mutual then
    for c in cmd[1].getArgs do processCommand inputCtx src c parseError?
  else if declCommandKinds.contains k then
    let decl := if k == `LeanExtract.Compat.irreducibleDef then cmd else cmd[1]
    let scope := currentScope (← get).scopes
    let opts := (← get).cmdState.scopes.head!.opts
    let autoImplicit? := match opts.find? `autoImplicit with
      | some (.ofBool b) => some b
      | _ => none
    let (j, aux) := declarationJson src scope cmd cmd[0] decl parseError? autoImplicit?
    modify fun s => { s with decls := s.decls.push j, aux := s.aux ++ aux,
                             lastDecl? := some s.decls.size }
    return
  modify fun s => { s with lastDecl? := none }

def headerImports (hdr : Syntax) : Array Name :=
  (collectKinds hdr ``Lean.Parser.Module.import).filterMap fun i => (collectIdents i).back?.map (·.getId)

def moduleNameOf (relPath : String) : Name :=
  let p := if relPath.endsWith ".lean" then (relPath.dropEnd 5).copy else relPath
  (p.split (· == '/') |>.toList).foldl (fun n c => if c.isEmpty then n else .str n c.toString) .anonymous

def processFile (root : System.FilePath) (relPath : String) (env : Environment) :
    IO FileResult := do
  let input ← IO.FS.readFile (root / relPath)
  let inputCtx := mkInputContext input relPath
  let src : Src := { input := inputCtx.inputString, fileMap := inputCtx.fileMap }
  let (hdr, mps, msgs0) ← parseHeader inputCtx
  let imports := (headerImports hdr).map nameStr
  let cmdState := Command.mkState env {} {}
  let init : FState := { scopes := #[{ kind := "root", header := .anonymous, ns := .anonymous, opens := #[], vars := #[] }], cmdState }
  let msgToWarning (m : Message) : IO Json := do
    return warning "parse_error" m.pos.line m.pos.column (← m.data.toString)
  let loop : FM Unit := do
    for m in msgs0.toList do
      let w ← msgToWarning m
      modify fun s => { s with warnings := s.warnings.push w }
    let mut mps := mps
    let mut nCmds := 0
    repeat
      let cs := (← get).cmdState
      let scope := cs.scopes.head!
      let pmctx : ParserModuleContext := {
        env := cs.env, options := scope.opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls }
      let (cmd, mps', msgs) := parseCommand inputCtx pmctx mps {}
      mps := mps'
      if isTerminalCommand cmd then break
      nCmds := nCmds + 1
      let errs ← msgs.toList.mapM fun m => do return (m, ← m.data.toString)
      for (m, _) in errs do
        let w ← msgToWarning m
        modify fun s => { s with warnings := s.warnings.push w }
      -- Errors positioned before this command's start come from unparsable text that
      -- followed the previous command; the rest belong to this command.
      let cmdPos := (cmd.getPos? (canonicalOnly := false)).map inputCtx.fileMap.toPosition
      let before (p : Position) : Bool := match cmdPos with
        | some c => p.line < c.line || (p.line == c.line && p.column < c.column)
        | none => true
      let fmt (m : Message) (t : String) := s!"{m.pos.line}:{m.pos.column}: {t}"
      let pre := errs.filter (before ·.1.pos)
      let own := errs.filter (!before ·.1.pos)
      if let some (m, t) := pre.head? then
        if let some i := (← get).lastDecl? then
          let note := s!"unparsable text after the declaration (its body may be truncated) at {fmt m t}"
          let upd (d : Json) : Json :=
            let prev := match d.getObjValAs? String "parse_error" with | .ok p => p ++ "; " | _ => ""
            (d.setObjValAs! "parse_status" "partial").setObjValAs! "parse_error" (prev ++ note)
          modify fun s => { s with decls := s.decls.modify i upd }
      let errText? : Option String := own.head?.map fun (m, t) => fmt m t
      if cmdPos.isNone then continue
      processCommand inputCtx src cmd errText?
  let ((), st) ← loop.run init
  let json := Json.mkObj [
    ("file", relPath), ("module", nameStr (moduleNameOf relPath)),
    ("imports", toJson imports),
    ("declarations", toJson st.decls), ("aux_names", toJson st.aux),
    ("warnings", toJson st.warnings)]
  return { json, extCmds := if st.hasExt then st.extCmds else #[], env := st.cmdState.env }

/-! ## Repository driver -/

def readHeaderImports (root : System.FilePath) (relPath : String) : IO (Array Name) := do
  let input ← IO.FS.readFile (root / relPath)
  let inputCtx := mkInputContext input relPath
  let (hdr, _, _) ← parseHeader inputCtx
  return headerImports hdr

partial def topoSort (mods : Array Name) (deps : NameMap (Array Name)) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut out := #[]
  -- iterative DFS to avoid deep recursion on large repositories
  for m in mods do
    if visited.contains m then continue
    let mut stack : Array (Name × Bool) := #[(m, false)]
    while !stack.isEmpty do
      let (n, done) := stack.back!
      stack := stack.pop
      if done then out := out.push n; continue
      if visited.contains n then continue
      visited := visited.insert n
      stack := stack.push (n, true)
      for d in (deps.find? n).getD #[] do
        if !visited.contains d && deps.contains d then stack := stack.push (d, false)
  return out

def runExtract (sysroot : System.FilePath) (root : System.FilePath) (files : Array String) : IO Unit := do
  let baseEnv ← loadBaseEnv sysroot [← ownLibDir]
  let stdout ← IO.getStdout
  -- module graph restricted to the repository
  let mut fileOf : NameMap String := {}
  for f in files do fileOf := fileOf.insert (moduleNameOf f) f
  let mut deps : NameMap (Array Name) := {}
  for f in files do
    let imps ← try readHeaderImports root f catch _ => pure #[]
    deps := deps.insert (moduleNameOf f) (imps.filter fileOf.contains)
  let order := topoSort (files.map moduleNameOf) deps
  -- transitive closures (in topological order) for syntax-extension replay
  let mut closure : NameMap (Array Name) := {}   -- ordered list of repo modules imported (transitively)
  let mut extOf : NameMap (Array Syntax) := {}
  let mut envOf : NameMap Environment := {}
  for m in order do
    let f := (fileOf.find? m).getD ""
    let ds := (deps.find? m).getD #[]
    -- ordered closure: dependencies' closures, then the dependencies themselves
    let mut seen : NameSet := {}
    let mut cl : Array Name := #[]
    for d in ds do
      for x in ((closure.find? d).getD #[]).push d do
        unless seen.contains x do seen := seen.insert x; cl := cl.push x
    closure := closure.insert m cl
    -- starting environment: the cached env of the import with the largest closure
    let best? := ds.foldl (fun (acc : Option Name) d =>
      match acc with
      | none => some d
      | some b => if ((closure.find? d).getD #[]).size > ((closure.find? b).getD #[]).size then some d else some b) none
    let mut env := baseEnv
    let mut present : NameSet := {}
    if let some b := best? then
      if let some e := envOf.find? b then
        env := e
        for x in ((closure.find? b).getD #[]).push b do present := present.insert x
    let replay := cl.filter (!present.contains ·)
    let fileJson ← try
        if !replay.isEmpty then
          let inputCtx := mkInputContext "" "<replay>"
          for r in replay do
            let cmds := (extOf.find? r).getD #[]
            if cmds.isEmpty then continue
            let mut cs := Command.mkState env {} {}
            for c in cmds do
              let (cs', _) ← runCmd inputCtx cs c
              cs := cs'
            env := cs.env
        let res ← processFile root f env
        extOf := extOf.insert m res.extCmds
        -- only cache environments that differ from their starting point
        if !res.extCmds.isEmpty || best?.isNone || !replay.isEmpty then
          envOf := envOf.insert m res.env
        else if let some b := best? then
          if let some e := envOf.find? b then envOf := envOf.insert m e
        pure res.json
      catch e =>
        pure (Json.mkObj [("file", f), ("module", nameStr m), ("declarations", Json.arr #[]),
          ("aux_names", Json.arr #[]), ("imports", Json.arr #[]),
          ("warnings", toJson #[warning "file_error" 0 0 (toString e)])])
    stdout.putStrLn fileJson.compress
    stdout.flush

def runNames (sysroot : System.FilePath) : IO Unit := do
  let env ← loadBaseEnv sysroot [← ownLibDir]
  let stdout ← IO.getStdout
  env.constants.forM fun n _ => do
    if !n.isInternal && !(`LeanExtract).isPrefixOf n then
      stdout.putStrLn (nameStr n)

def dumpFile (env : Environment) (path : String) : IO Unit := do
  let input ← IO.FS.readFile path
  let inputCtx := mkInputContext input path
  let src : Src := { input := inputCtx.inputString, fileMap := inputCtx.fileMap }
  let (hdr, st, msgs) ← parseHeader inputCtx
  IO.print (dumpSyntax src hdr)
  let mut st := st
  let mut msgs := msgs
  repeat
    let (cmd, st', msgs') := parseCommand inputCtx { env, options := {} } st msgs
    st := st'; msgs := msgs'
    if isTerminalCommand cmd then break
    IO.print (dumpSyntax src cmd)
  for m in msgs.toList do
    IO.eprintln (← m.toString)

def usage : String :=
  "usage:\n  lean-extract extract --sysroot DIR --root DIR --files-from FILE\n  lean-extract names --sysroot DIR\n  lean-extract dump --sysroot DIR FILE"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["extract", "--sysroot", sysroot, "--root", root, "--files-from", listFile] =>
    let files := (← IO.FS.lines listFile).filter (!·.isEmpty)
    runExtract sysroot root files
    return 0
  | ["names", "--sysroot", sysroot] =>
    runNames sysroot
    return 0
  | ["dump", "--sysroot", sysroot, path] =>
    let env ← loadBaseEnv sysroot [← ownLibDir]
    dumpFile env path
    return 0
  | _ => IO.eprintln usage; return 1

end LeanExtract
