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

Files are processed in import order. Each file runs inside its own scope of the scoped
environment extensions, which is popped afterwards, so `local` notation and root-level `open`s
do not leak. What the file added to the parser is collected as a `ModExt`. An importer starts
from the cached environment of one import and adds the `ModExt`s of the rest (`replayModExt`).

The code only uses APIs that exist from Lean 4.28 to 4.37. Match `ParserExtension.OLeanEntry`
constructors by named arguments, because their fields change between versions.
-/

namespace LeanExtract
open Lean Parser Elab

def extCommandKinds : List SyntaxNodeKind :=
  [`Lean.Parser.Command.syntax, `Lean.Parser.Command.syntaxAbbrev, `Lean.Parser.Command.syntaxCat,
   `Lean.Parser.Command.notation, `Lean.Parser.Command.mixfix, `Lean.Parser.Command.macro,
   `Lean.Parser.Command.macro_rules, `Lean.Parser.Command.elab, `Lean.Parser.Command.elab_rules,
   `Lean.Parser.Command.binderPredicate, `Lean.Parser.Command.notationItem,
   `LeanExtract.Compat.notation3]

def scopeCommandKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
   ``Lean.Parser.Command.open, ``Lean.Parser.Command.set_option]

def declCommandKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.declaration, `LeanExtract.Compat.lemmaCmd, `LeanExtract.Compat.irreducibleDef,
   `LeanExtract.Compat.proofWanted]

partial def isExtCommand (cmd : Syntax) : Bool :=
  extCommandKinds.contains cmd.getKind ||
  (cmd.getKind == ``Lean.Parser.Command.in && isExtCommand cmd[2]) ||
  -- Mathlib's `scoped[NS] notation ...` (but not `scoped[NS] attribute ...`)
  (cmd.getKind == `LeanExtract.Compat.scopedNS && isExtCommand cmd[6])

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

def parserContext (cs : Command.State) : ParserModuleContext :=
  let scope := cs.scopes.head!
  { env := cs.env, options := scope.opts,
    currNamespace := scope.currNamespace, openDecls := scope.openDecls }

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

/-- Drop source positions. Stored extension commands are replayed in other files, where their
positions would point into the wrong input (and would keep the whole source file alive). -/
partial def eraseSourceInfo : Syntax → Syntax
  | .node _ k args => .node .none k (args.map eraseSourceInfo)
  | .atom _ v => .atom .none v
  | .ident _ _ v pre => .ident .none (toString v).toRawSubstring v pre
  | .missing => .missing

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

/-- `open A B C` fails as a whole if any namespace is unknown. That is common here: namespaces
introduced by declarations (`inductive Foo`, `structure Bar`) never exist because we do not
elaborate them, so the scoped syntax of the remaining namespaces would never be activated.
Keep only the namespaces that resolve; `none` if none does. -/
def filterOpenCmd (cs : Command.State) (cmd : Syntax) : Option Syntax := Id.run do
  let decl := cmd[1]
  let idx? := if decl.getKind == ``Lean.Parser.Command.openSimple then some 0
    else if decl.getKind == ``Lean.Parser.Command.openScoped then some 1 else none
  let some idx := idx? | return some cmd
  let scope := cs.scopes.head!
  let mut openDecls := scope.openDecls
  let mut kept := #[]
  for id in decl[idx].getArgs do
    let nss := ResolveName.resolveNamespace cs.env scope.currNamespace openDecls id.getId
    unless nss.isEmpty do
      kept := kept.push id
      openDecls := nss.map (OpenDecl.simple · []) ++ openDecls
  if kept.isEmpty then return none
  return some (cmd.setArg 1 (decl.setArg idx (decl[idx].setArgs kept)))

/-- The `syntax` part of a `macro`/`elab` command (its body may need code we do not have, e.g. an
`elab` mentioning ``` ``LTS.mk ```, but later uses only need the parser). -/
def syntaxOnly? (cmd : Syntax) : Option Syntax :=
  let k := cmd.getKind
  if k == ``Lean.Parser.Command.macro || k == ``Lean.Parser.Command.elab then
    some <| mkNode ``Lean.Parser.Command.syntax #[cmd[0], mkNullNode, cmd[2], mkAtom "syntax",
      cmd[4], cmd[5], cmd[6], mkNullNode (cmd[7].getArgs.map (·[1])), mkAtom ":", cmd[8][1]]
  else none

/-! ## Per-file processing -/

/-- A `syntax foo := ...` abbreviation with the command scope (namespace, `open`s, options) it
was defined in. Importers' own `syntax` commands refer to the constant it declares, which parser
entries do not provide, so it is re-elaborated in every importer. -/
structure SyntaxAbbrev where
  currNamespace : Name
  openDecls : List OpenDecl
  opts : Options
  cmd : Syntax

def mkSyntaxAbbrev (cs : Command.State) (cmd : Syntax) : SyntaxAbbrev :=
  let sc := cs.scopes.head!
  { currNamespace := sc.currNamespace, openDecls := sc.openDecls, opts := sc.opts,
    cmd := eraseSourceInfo (stripAttributes cmd) }

def replaySyntaxAbbrev (env : Environment) (a : SyntaxAbbrev) : IO Environment := do
  let s := { Command.mkState env {} {} with scopes :=
    [{ header := "", currNamespace := a.currNamespace, openDecls := a.openDecls, opts := a.opts }] }
  return (← runCmd (mkInputContext "" "<replay>") s a.cmd).1.env

/-- What importing files need from a module to parse like Lean would. -/
structure ModExt where
  /-- parser-extension entries (tokens, kinds, categories, parsers; global or scoped), oldest first -/
  parserEntries : Array (ScopedEnvExtension.Entry ParserExtension.Entry) := #[]
  abbrevs : Array SyntaxAbbrev := #[]
  /-- namespaces opened or created by the module (so that importers can `open` them) -/
  namespaces : Array Name := #[]

def ModExt.isEmpty (x : ModExt) : Bool :=
  x.parserEntries.isEmpty && x.abbrevs.isEmpty && x.namespaces.isEmpty

def parserNewEntries (env : Environment) : List (ScopedEnvExtension.Entry ParserExtension.OLeanEntry) :=
  (parserExtension.ext.getState env).newEntries

/-- The parser entries added to `env` since `parserNewEntries` had length `n0` (oldest first),
with their parsers instantiated (they are only stored as constant names). -/
def collectParserEntries (env : Environment) (n0 : Nat) :
    IO (Array (ScopedEnvExtension.Entry ParserExtension.Entry)) := do
  let new := parserNewEntries env
  let olean := (new.take (new.length - n0)).toArray.reverse
  let cats := (parserExtension.getState env).categories
  let mk (e : ParserExtension.OLeanEntry) : IO (Option ParserExtension.Entry) := do
    match e with
    | .token tk => return some (.token tk)
    | .kind k => return some (.kind k)
    | .category c d b => return some (.category c d b)
    -- named arguments: Lean 4.37 added `leading`/`firstTokens` fields to this constructor
    | .parser (catName := cat) (declName := declName) (prio := prio) .. =>
      try
        let (leading, p) ← (mkParserOfConstant cats declName).run { env, opts := {} }
        return some (.parser cat declName leading p prio)
      catch ex =>
        IO.eprintln s!"[lean-extract] parser {declName} is not replayed in importing files: {ex}"
        return none
  let mut out := #[]
  for e in olean do
    match e with
    | .global a => if let some b ← mk a then out := out.push (.global b)
    | .scoped ns a => if let some b ← mk a then out := out.push (.scoped ns b)
  return out

/-- Register `ns` and all its prefixes as namespaces. -/
partial def registerNamespaces (env : Environment) : Name → Environment
  | .anonymous => env
  | ns => registerNamespaces (env.registerNamespace ns) ns.getPrefix

/-- Make the syntax of module `x` available in `env` (scoped entries are registered, not activated). -/
def replayModExt (env : Environment) (x : ModExt) : IO Environment := do
  let mut env := x.namespaces.foldl registerNamespaces env
  for e in x.parserEntries do
    -- also the namespaces of generated parser constants (`A.B.«term_⊠_»`), as their declarations would
    let withNs (b : ParserExtension.Entry) := match b with
      | .parser _ declName .. => registerNamespaces env declName.getPrefix
      | _ => env
    env := match e with
      | .global b => parserExtension.addEntry (withNs b) b
      | .scoped ns b => parserExtension.addScopedEntry (registerNamespaces (withNs b) ns) ns b
  x.abbrevs.foldlM replaySyntaxAbbrev env

structure FileResult where
  json : Json
  modExt : ModExt
  env : Environment

structure FState where
  scopes : Array ScopeEntry
  cmdState : Command.State
  decls : Array Json := #[]
  aux : Array Json := #[]
  warnings : Array Json := #[]
  abbrevs : Array SyntaxAbbrev := #[]
  namespaces : Array Name := #[]
  lastDecl? : Option Nat := none   -- index of the last declaration, while no other command followed

def warning (kind : String) (line col : Nat) (msg : String) : Json :=
  Json.mkObj [("kind", kind), ("line", line), ("col", col), ("message", msg)]

abbrev FM := StateT FState IO

def addWarning (kind : String) (line col : Nat) (msg : String) : FM Unit :=
  modify fun s => { s with warnings := s.warnings.push (warning kind line col msg) }

/-- A `syntax_extension` warning at the line of `cmd`. -/
def warnExt (src : Src) (cmd : Syntax) (msg : String) : FM Unit :=
  addWarning "syntax_extension" ((src.startLine? cmd).getD 0) 0 msg

def setCmdState (cs : Command.State) : FM Unit :=
  modify fun s => { s with cmdState := cs }

def modifyTopScope (f : ScopeEntry → ScopeEntry) : FM Unit :=
  modify fun s => { s with scopes := s.scopes.modify (s.scopes.size - 1) f }

def pushScope (kind : String) (header : Name) : FM Unit := do
  let scopes := (← get).scopes
  let top := scopes.back!
  let ns := if kind == "namespace" then top.ns ++ header else top.ns
  modify fun s => { s with scopes := s.scopes.push { kind, header, ns, opens := top.opens, vars := #[] } }

def popScopes (n : Nat) : FM Unit := do
  for _ in [0:n] do
    modify fun s => if s.scopes.size > 1 then { s with scopes := s.scopes.pop } else s

def addOpens (ns : Array Name) : FM Unit :=
  modifyTopScope fun top => { top with opens := top.opens ++ ns }

def addVars (vs : Array Json) : FM Unit :=
  modifyTopScope fun top => { top with vars := top.vars ++ vs }

/-! ## Notation-generating attributes

Some attributes register notation when they run, e.g. cslib's `@[reduction_sys "βᶠ"]` (adds
`M ⭢βᶠ N` and `M ↠βᶠ N`) or `@[lts lts "β"]` (adds `p [μ]⭢β q`). We never run attributes, so for
the known ones we elaborate the `scoped notation` they would create instead. -/

partial def leafTexts : Syntax → Array String
  | .atom _ v => #[v]
  | .ident _ raw _ _ => #[raw.toString]
  | .node _ _ args => args.foldl (fun acc a => acc ++ leafTexts a) #[]
  | .missing => #[]

/-- Notation commands (source text) generated by attribute `attr` on declaration `declName`. -/
def notationAttrCommands (declName : String) (attr : Syntax) : Array String := Id.run do
  let leaves := leafTexts attr
  let some head := leaves[0]? | return #[]
  let sym := match (collectKinds attr strLitKind)[0]? >>= (·.isStrLit?) with
    | some s => s.trimAscii.toString
    | none => ""
  let sp := if sym.isEmpty then "" else sym ++ " "
  if head == "reduction_sys" then
    return #[s!"scoped notation t:39 \" ⭢{sp}\" t':39 => {declName} t t'",
             s!"scoped notation t:39 \" ↠{sp}\" t':39 => Relation.ReflTransGen {declName} t t'"]
  if head == "lts" then
    let some lts := leaves[1]? | return #[]
    return #[s!"scoped notation t:39 \"[\" μ \"]⭢{sp}\" t':39 => {lts} μ t t'",
             s!"scoped notation t:39 \"[\" μs \"]↠{sp}\" t':39 => {lts} μs t t'"]
  return #[]

def applyNotationAttrs (src : Src) (cmd : Syntax) (declName : String) (insts : Array Syntax) :
    FM Unit := do
  for inst in insts do
    for text in notationAttrCommands declName inst[1] do
      let cs := (← get).cmdState
      let inputCtx := mkInputContext text "<attribute>"
      let (gen, _, msgs) := parseCommand inputCtx (parserContext cs) {} {}
      let (cs', err?) ← if msgs.hasErrors then pure (cs, some s!"cannot parse `{text}`")
        else runExtCmd inputCtx cs gen
      match err? with
      | none => setCmdState cs'
      | some e => warnExt src cmd s!"could not create the notation of attribute `{inst[1].prettyPrint}`: {e}"

/-- A repository may redefine syntax that `Compat` provides (Mathlib's own `lemma`, `scoped[NS]`,
`notation3`, ...), which makes the command ambiguous. Prefer the `Compat` reading, whose meaning
the driver knows, then any reading the driver handles. -/
def resolveCommandChoice (cmd : Syntax) : Syntax :=
  if cmd.getKind != choiceKind then cmd else
  let alts := cmd.getArgs
  let known (a : Syntax) := isExtCommand a || declCommandKinds.contains a.getKind
  match alts.find? (fun a => (`LeanExtract.Compat).isPrefixOf a.getKind) <|> alts.find? known with
  | some a => a
  | none => alts.getD 0 cmd

/-- Elaborate a syntax-extension or scope command, so that later commands parse as in Lean. -/
def elabParserCommand (inputCtx : InputContext) (src : Src) (cmd : Syntax) : FM Unit := do
  let cs0 := (← get).cmdState
  let some c := if cmd.getKind == ``Lean.Parser.Command.open then filterOpenCmd cs0 cmd else some cmd
    | return
  let (cs, err?) ← runExtCmd inputCtx cs0 c
  let some e := err? | do
    setCmdState cs
    if cmd.getKind == ``Lean.Parser.Command.syntaxAbbrev then
      modify fun s => { s with abbrevs := s.abbrevs.push (mkSyntaxAbbrev cs0 cmd) }
  -- the body of a `macro`/`elab` failed (e.g. it needs code we do not have): load its syntax only
  if let some stx := syntaxOnly? cmd then
    let (cs', err'?) ← runCmd inputCtx cs0 stx
    if err'?.isNone then
      setCmdState cs'
      warnExt src cmd s!"could not interpret the body of this macro/elab, only its syntax was loaded: {e}"
      return
  setCmdState cs
  if isExtCommand cmd then
    warnExt src cmd s!"could not interpret syntax extension (later uses may fail to parse): {e}"

partial def processCommand (inputCtx : InputContext) (src : Src) (cmd : Syntax)
    (parseError? : Option String) : FM Unit := do
  let cmd := resolveCommandChoice cmd
  let k := cmd.getKind
  -- `scoped[NS] attribute [...] foo` is not executed, but it creates namespace `NS` (later `open NS`)
  if k == `LeanExtract.Compat.scopedNS then
    let ns := cmd[4].getId
    modify fun s => { s with cmdState := { s.cmdState with env := registerNamespaces s.cmdState.env ns },
                             namespaces := s.namespaces.push ns }
  -- 1. keep the parser environment in sync with syntax extensions / scopes
  if isExtCommand cmd || scopeCommandKinds.contains k then
    elabParserCommand inputCtx src cmd
  -- 2. syntactic bookkeeping and extraction
  if k == ``Lean.Parser.Command.namespace then
    for c in cmd[1].getId.components do pushScope "namespace" c
    modify fun s => { s with namespaces := s.namespaces.push s.cmdState.scopes.head!.currNamespace }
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
    -- the binders are the last child (Lean 4.36 added an optional visibility modifier in front)
    addVars (cmd[cmd.getNumArgs - 1].getArgs.map (binderJson src))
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
    let declName := match findKind? decl ``Lean.Parser.Command.declId with
      | some d => d[0].getId.toString
      | none => "id"
    applyNotationAttrs src cmd declName (collectKinds cmd[0] ``Lean.Parser.Term.attrInstance)
    return
  else if k == ``Lean.Parser.Command.attribute then
    -- `attribute [lts foo] bar`
    let insts := cmd[2].getSepArgs.filter (·.getKind == ``Lean.Parser.Term.attrInstance)
    for id in cmd[4].getArgs do
      applyNotationAttrs src cmd id.getId.toString insts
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
  -- The file runs in its own scoped-extension scope: `local` entries and root-level `open`
  -- activations must not survive into importers that start from this file's environment.
  let scopedExts ← scopedEnvExtensionsRef.get
  let depth (env : Environment) := (parserExtension.ext.getState env).stateStack.length
  let depth0 := depth env
  let env := scopedExts.foldl (fun env ext => ext.pushScope env) env
  let cmdState := Command.mkState env {} {}
  let n0 := (parserNewEntries env).length
  let init : FState := { scopes := #[{ kind := "root", header := .anonymous, ns := .anonymous, opens := #[], vars := #[] }], cmdState }
  let loop : FM Unit := do
    for m in msgs0.toList do
      addWarning "parse_error" m.pos.line m.pos.column (← m.data.toString)
    let mut mps := mps
    repeat
      let (cmd, mps', msgs) := parseCommand inputCtx (parserContext (← get).cmdState) mps {}
      mps := mps'
      if isTerminalCommand cmd then break
      let errs ← msgs.toList.mapM fun m => do return (m, ← m.data.toString)
      for (m, t) in errs do
        addWarning "parse_error" m.pos.line m.pos.column t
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
  -- pop back to the starting depth (a file may end without closing its namespaces)
  let mut env' := st.cmdState.env
  while depth env' > depth0 do
    env' := scopedExts.foldl (fun env ext => ext.popScope env) env'
  let modExt : ModExt := {
    parserEntries := ← collectParserEntries env' n0
    abbrevs := st.abbrevs
    namespaces := st.namespaces }
  return { json, modExt, env := env' }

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
      for d in (deps.get? n).getD #[] do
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
  let mut extOf : NameMap ModExt := {}
  let mut envOf : NameMap Environment := {}
  -- cached environments are only needed until their last importer has been processed
  let mut lastUse : NameMap Nat := {}
  for h : i in [0:order.size] do
    for d in (deps.get? order[i]).getD #[] do lastUse := lastUse.insert d i
  for h : i in [0:order.size] do
    let m := order[i]
    let f := (fileOf.get? m).getD ""
    let ds := (deps.get? m).getD #[]
    -- ordered closure: dependencies' closures, then the dependencies themselves
    let mut seen : NameSet := {}
    let mut cl : Array Name := #[]
    for d in ds do
      for x in ((closure.get? d).getD #[]).push d do
        unless seen.contains x do seen := seen.insert x; cl := cl.push x
    closure := closure.insert m cl
    let closureOf (d : Name) := (closure.get? d).getD #[]
    -- starting environment: the cached env of the import with the largest closure
    let best? := ds.foldl (fun acc d => match acc with
      | some b => if (closureOf d).size > (closureOf b).size then some d else some b
      | none => some d) none
    let mut env := baseEnv
    let mut present : NameSet := {}
    if let some b := best? then
      if let some e := envOf.get? b then
        env := e
        for x in (closureOf b).push b do present := present.insert x
    let replay := cl.filter (!present.contains ·)
    let fileJson ← try
        for r in replay do
          if let some x := extOf.get? r then
            env ← replayModExt env x
        let res ← processFile root f env
        unless res.modExt.isEmpty do extOf := extOf.insert m res.modExt
        -- only cache environments that differ from their starting point
        if !res.modExt.isEmpty || best?.isNone || !replay.isEmpty then
          envOf := envOf.insert m res.env
        else if let some b := best? then
          if let some e := envOf.get? b then envOf := envOf.insert m e
        pure res.json
      catch e =>
        pure (Json.mkObj [("file", f), ("module", nameStr m), ("declarations", Json.arr #[]),
          ("aux_names", Json.arr #[]), ("imports", Json.arr #[]),
          ("warnings", toJson #[warning "file_error" 0 0 (toString e)])])
    stdout.putStrLn fileJson.compress
    stdout.flush
    for d in ds do
      if lastUse.get? d == some i then envOf := envOf.erase d
    if !lastUse.contains m then envOf := envOf.erase m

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
