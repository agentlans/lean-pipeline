import LeanExtract.Basic

/-!
# Syntax-tree traversal

Turns parsed declaration commands into JSON records containing

* the declaration header (name, kind, parameters, statement, location),
* the identifiers referenced in the statement and in the body (unresolved; name
  resolution is done repository-wide by the Python layer),
* a syntactic proof outline (tactic steps, branches, intermediate assertions, nested blocks).

Nothing here elaborates anything; everything is read off the syntax tree.
-/

namespace LeanExtract
open Lean Parser

/-! ## Small syntax utilities -/

def nameStr (n : Name) : String := n.toString (escape := false)

partial def firstAtom? : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? firstAtom?
  | _ => none

partial def collectIdents (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .ident _ _ n _ => if n.isAnonymous then acc else acc.push stx
  | .node _ k args =>
    if k == `hygieneInfo then acc
    else args.foldl (fun acc a => collectIdents a acc) acc
  | _ => acc

partial def findKind? (stx : Syntax) (k : SyntaxNodeKind) : Option Syntax :=
  if stx.getKind == k then some stx else
  match stx with
  | .node _ _ args => args.findSome? (findKind? · k)
  | _ => none

/-- All nodes of kind `k` (not descending into matches). -/
partial def collectKinds (stx : Syntax) (k : SyntaxNodeKind) : Array Syntax :=
  if stx.getKind == k then #[stx] else
  stx.getArgs.foldl (fun acc a => acc ++ collectKinds a k) #[]

/-- Direct child (searching through `null` nodes) of one of the given kinds. -/
partial def childOfKind? (stx : Syntax) (ks : List SyntaxNodeKind) : Option Syntax :=
  stx.getArgs.findSome? fun a =>
    if ks.contains a.getKind then some a
    else if a.getKind == nullKind then childOfKind? a ks
    else none

def shorten (s : String) (n : Nat := 160) : String :=
  let s := " ".intercalate (s.split (fun c => c == '\n' || c == '\t') |>.toList.map (·.toString.trimAscii.copy) |>.filter (· ≠ ""))
  if s.length ≤ n then s else (s.take n).copy ++ " …"

def tacticSeqKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
   ``Lean.Parser.Tactic.tacticSeqBracketed, `Lean.Parser.Tactic.Conv.convSeq]

/-- Individual tactics of a `tacticSeq` (skipping separators). -/
partial def seqTactics (seq : Syntax) : Array Syntax :=
  let k := seq.getKind
  if k == ``Lean.Parser.Tactic.tacticSeq || k == `Lean.Parser.Tactic.Conv.convSeq then
    seq.getArgs.foldl (fun acc a => acc ++ seqTactics a) #[]
  else if k == ``Lean.Parser.Tactic.tacticSeq1Indented || k == ``Lean.Parser.Tactic.tacticSeqBracketed
      || k == `Lean.Parser.Tactic.Conv.convSeq1Indented || k == `Lean.Parser.Tactic.Conv.convSeqBracketed then
    seq.getArgs.foldl (fun acc a =>
      if a.getKind == nullKind then
        acc ++ a.getArgs.filter (fun t => t.getKind != nullKind && !t.isAtom && !t.isMissing)
      else acc) #[]
  else if k == nullKind then seq.getArgs.foldl (fun acc a => acc ++ seqTactics a) #[]
  else #[seq]

/-! ## Walker state -/

structure Ref where
  name : Name
  line : Nat

structure StepAcc where
  refs : Array Ref := #[]
  introduces : Array Name := #[]
  assertions : Array Json := #[]
  blocks : Array Json := #[]
  targets : Array String := #[]

structure WState where
  cur : StepAcc := {}
  allRefs : Array Ref := #[]
  locals : Array Name := #[]
  patternIdents : Array Name := #[]

structure WCtx where
  src : Src
  depth : Nat := 0
  kw : Option String := none   -- enclosing `have`/`let`/... keyword

abbrev WM := ReaderT WCtx (StateM WState)

def lineOf (stx : Syntax) : WM Nat := do
  return ((← read).src.startLine? stx).getD 0

def textOf (stx : Syntax) : WM String := do return (← read).src.text stx

def addRef (id : Syntax) : WM Unit := do
  let n := id.getId
  if n.isAnonymous then return
  let r : Ref := { name := n, line := ← lineOf id }
  modify fun s => { s with allRefs := s.allRefs.push r, cur := { s.cur with refs := s.cur.refs.push r } }

def addLocalName (n : Name) (introduce := true) : WM Unit := do
  if n.isAnonymous then return
  modify fun s => { s with
    locals := if s.locals.contains n then s.locals else s.locals.push n
    cur := if introduce then { s.cur with introduces := s.cur.introduces.push n } else s.cur }

def bindIdents (stx : Syntax) (introduce := true) : WM Unit := do
  for id in collectIdents stx do addLocalName id.getId introduce

def addPatternIdents (stx : Syntax) : WM Unit := do
  for id in collectIdents stx do
    modify fun s => { s with patternIdents := s.patternIdents.push id.getId }

def addAssertion (kind : String) (name : Option String) (type? : Option String) (line : Nat) : WM Unit := do
  let j := Json.mkObj [("kind", kind), ("name", toJson name), ("type", toJson type?), ("line", line)]
  modify fun s => { s with cur := { s.cur with assertions := s.cur.assertions.push j } }

def addTarget (t : String) : WM Unit :=
  modify fun s => { s with cur := { s.cur with targets := s.cur.targets.push t } }

def uniqNames (rs : Array Ref) : Array String := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out := #[]
  for r in rs do
    unless seen.contains r.name do
      seen := seen.insert r.name
      out := out.push (nameStr r.name)
  return out

/-- Run `act` with a fresh step accumulator, restoring the parent's afterwards. -/
def isolated (act : WM α) : WM (α × StepAcc) := do
  let saved := (← get).cur
  modify fun s => { s with cur := {} }
  let a ← withReader (fun c => { c with depth := c.depth + 1 }) act
  let acc := (← get).cur
  modify fun s => { s with cur := saved }
  return (a, acc)

def pushBlock (j : Json) : WM Unit :=
  modify fun s => { s with cur := { s.cur with blocks := s.cur.blocks.push j } }

def stepJson (src : Src) (t : Syntax) (head : List (String × Json)) (acc : StepAcc) : Json :=
  Json.mkObj <| head ++ ([
    ("line", (src.startLine? t).getD 0), ("end_line", (src.endLine? t).getD 0),
    ("text", shorten (src.text t)),
    ("refs", toJson (uniqNames acc.refs)),
    ("introduces", toJson (acc.introduces.map nameStr)),
    ("targets", toJson acc.targets),
    ("assertions", toJson acc.assertions),
    ("blocks", toJson acc.blocks)] : List (String × Json))

def mkBlock (context : String) (label : Option String) (vars : Array String) (line : Nat)
    (steps : Array Json) : Json :=
  Json.mkObj [("context", context), ("label", toJson label), ("vars", toJson vars),
    ("line", line), ("steps", toJson steps)]

/-! ## Tactic names -/

def genericTacticName (stx : Syntax) : String :=
  let base := nameStr stx[0].getId
  let suffix := (firstAtom? stx[1]).getD ""
  base ++ suffix

def tacticName (stx : Syntax) : String :=
  let k := stx.getKind
  if k == `LeanExtract.Compat.genericTactic then genericTacticName stx
  else if k == ``Lean.Parser.Tactic.«tactic_<;>_» then "<;>"
  else if k == ``Lean.cdot then "·"
  else match stx[0] with
    | .atom _ v => v.trimAscii.copy
    | _ => ((firstAtom? stx).map (·.trimAscii.copy)).getD (nameStr k)

/-- Tactics after which identifiers in the first argument (before `:=`, `:` or `using`)
are binders rather than references. -/
def binderFirstGeneric : List String :=
  ["set", "set!", "choose", "choose!", "by_contra", "by_contra!", "contrapose", "contrapose!",
   "wlog", "lift", "obtain", "rsuffices", "by_cases!", "intro'", "rintro'", "peel", "induction'",
   "cases'", "rcases'", "ext1", "funext"]

/-! ## The walker -/

def binderKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
   ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.instBinder]

def letDeclKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.letIdDecl, ``Lean.Parser.Term.letPatDecl, ``Lean.Parser.Term.letEqnsDecl,
   `Lean.Parser.Term.haveIdDecl, `Lean.Parser.Term.haveEqnsDecl, `Lean.Parser.Term.havePatDecl]

def assertionKeywords : List String :=
  ["have", "let", "haveI", "letI", "have'", "let'", "replace", "let rec", "where"]

def typeOfOptType (stx : Syntax) : WM (Option String) := do
  match findKind? stx ``Lean.Parser.Term.typeSpec with
  | some ts => return some (← textOf ts[1])
  | none => return none

mutual

partial def walkArgs (args : Array Syntax) : WM Unit := do
  for a in args do walk a

/-- Process a tactic sequence into an array of step records. -/
partial def seqSteps (seq : Syntax) : WM (Array Json) := do
  let mut out := #[]
  for t in seqTactics seq do
    out := out.push (← tacticStep t)
  return out

/-- A block of steps nested under the current step. -/
partial def blockOfSeq (context : String) (label : Option String) (vars : Array String)
    (seq : Syntax) : WM Unit := do
  let line ← lineOf seq
  let (steps, _) ← isolated (seqSteps seq)
  pushBlock (mkBlock context label vars line steps)

partial def blockOfTerm (context : String) (label : Option String) (vars : Array String)
    (t : Syntax) : WM Unit := do
  if t.isMissing then return
  if t.getKind == ``Lean.Parser.Term.byTactic || t.getKind == ``Lean.Parser.Term.byTactic' then
    blockOfSeq context label vars t[1]
  else if tacticSeqKinds.contains t.getKind then
    blockOfSeq context label vars t
  else
    let line ← lineOf t
    let (step, _) ← isolated (termStep t)
    pushBlock (mkBlock context label vars line #[step])

/-- Record for a single tactic. -/
partial def tacticStep (t : Syntax) : WM Json := do
  let ((), acc) ← isolated (walkTactic t)
  return stepJson (← read).src t [("tactic", tacticName t)] acc

/-- Record for a term (term-mode proof, or a term nested in a structured position). -/
partial def termStep (t : Syntax) : WM Json := do
  let ((), acc) ← isolated (walk t)
  let head :=
    if t.isIdent then nameStr t.getId
    else if t.getKind == ``Lean.Parser.Term.app && t[0].isIdent then nameStr t[0].getId
    else nameStr (t.getKind.componentsRev.headD .anonymous)
  return stepJson (← read).src t [("tactic", "term"), ("head", head)] acc

/-- Walk the inside of one tactic node (the step accumulator is already fresh). -/
partial def walkTactic (t : Syntax) : WM Unit := do
  let k := t.getKind
  if k == ``Lean.Parser.Tactic.«tactic_<;>_» then
    let line ← lineOf t[0]
    let (s1, _) ← isolated (tacticStep t[0])
    pushBlock (mkBlock "then_first" none #[] line #[s1])
    let line2 ← lineOf t[2]
    let (s2, _) ← isolated (tacticStep t[2])
    pushBlock (mkBlock "then_all_goals" none #[] line2 #[s2])
  else if k == ``Lean.cdot then
    blockOfSeq "bullet" none #[] t[1]
  else if k == ``Lean.Parser.Tactic.case || k == ``Lean.Parser.Tactic.case' then
    -- case tag x y | tag2 => tacs
    let mut labels := #[]
    let mut vars := #[]
    for arg in t[1].getArgs do
      if arg.getKind == ``Lean.Parser.Tactic.caseArg then
        labels := labels.push (← textOf arg[0])
        for v in collectIdents arg[1] do
          vars := vars.push (nameStr v.getId); addLocalName v.getId
    blockOfSeq "case" (some (", ".intercalate labels.toList)) vars t[3]
  else if k == ``Lean.Parser.Tactic.«tacticNext_=>_» then
    let vs := collectIdents t[1]
    for v in vs do addLocalName v.getId
    blockOfSeq "next" none (vs.map (nameStr ·.getId)) t[3]
  else if k == ``Lean.Parser.Tactic.induction || k == ``Lean.Parser.Tactic.cases
      || k == ``Lean.Parser.Tactic.rcases then
    for tgt in t[1].getArgs do
      if tgt.getKind == ``Lean.Parser.Tactic.elimTarget then
        addTarget (← textOf tgt[1])
        bindIdents tgt[0]
        walk tgt[1]
    walkArgs (t.getArgs.extract 2 t.getNumArgs)
  else if k == `LeanExtract.Compat.inductionPrime || k == `LeanExtract.Compat.casesPrime then
    let tgtIdx := if k == `LeanExtract.Compat.casesPrime then 2 else 1
    if k == `LeanExtract.Compat.casesPrime then bindIdents t[1]
    addTarget (← textOf t[tgtIdx])
    walk t[tgtIdx]
    for a in t.getArgs.extract (tgtIdx + 1) t.getNumArgs do
      if a.getNumArgs > 0 && (firstAtom? a) == some "with" then bindIdents a else walk a
  else if k == ``Lean.Parser.Tactic.obtain then
    let pat ← textOf t[1]
    bindIdents t[1]
    let ty ← if t[2].getNumArgs > 0 then some <$> textOf t[2][1] else pure none
    addAssertion "obtain" (some pat) ty (← lineOf t)
    walkArgs (t.getArgs.extract 2 t.getNumArgs)
  else if k == `LeanExtract.Compat.genericTactic then
    walkGeneric t
  else if (firstAtom? t) == some "by_cases" then
    -- by_cases h : p
    bindIdents t[1]
    addTarget (← textOf t[2])
    walkArgs (t.getArgs.extract 2 t.getNumArgs)
  else if k == `LeanExtract.Compat.haveNoVal || k == `LeanExtract.Compat.sufficesNoVal then
    let kw := if k == `LeanExtract.Compat.haveNoVal then "have" else "suffices"
    let nm ← if t[1].getNumArgs > 0 then textOf t[1][0] else pure "this"
    addLocalName nm.toName
    addAssertion kw (some nm) (some (← textOf t[4])) (← lineOf t)
    walk t[2]; walk t[4]
  else if t[0].isAtom && t[0].getAtomVal.trimAscii == "show" then
    addAssertion "show" none (some (← textOf t[1])) (← lineOf t)
    walk t
  else
    walk t

/-- Mathlib-style tactics parsed by the generic rule: `name args*`. -/
partial def walkGeneric (t : Syntax) : WM Unit := do
  let name := genericTacticName t
  let args := t[2].getArgs
  let bindFirst := binderFirstGeneric.contains name
  let mut afterWith := false
  let mut beforeSep := true
  for a in args do
    let kw := if a.getKind == `LeanExtract.Compat.gtaKw then (firstAtom? a).map (·.trimAscii.copy) else none
    match kw with
    | some "with" => afterWith := true
    | some ":=" | some ":" | some "using" | some "at" => beforeSep := false
    | _ =>
      if a.getKind == `LeanExtract.Compat.gtaKw then pure ()
      else if afterWith || (bindFirst && beforeSep) then bindIdents a
      else if a.getKind == `LeanExtract.Compat.gtaTacticBlock then blockOfSeq "seq" none #[] a[1]
      else walk a
  if name == "set" || name == "set!" then
    if let some a := args[0]? then
      let ty? ← match args.findIdx? (fun a => (firstAtom? a).map (·.trimAscii) == some ":") with
        | some i => some <$> textOf (args[i+1]?.getD .missing)
        | none => pure none
      addAssertion "set" (some (← textOf a)) ty? (← lineOf t)
  if name == "induction'" || name == "cases'" || name == "rcases'" then
    if let some a := args[0]? then addTarget (← textOf a)

/-- Generic traversal of terms (and of tactic internals). -/
partial def walk (stx : Syntax) : WM Unit := do
  match stx with
  | .ident .. => addRef stx
  | .atom .. | .missing => pure ()
  | .node _ k args =>
    if k == choiceKind then
      -- ambiguous parse: inspect the first alternative only
      if let some a := args[0]? then walk a
    else if k == `hygieneInfo || k == ``Lean.Parser.Term.syntheticHole
        || k == ``Lean.Parser.Term.dotIdent || k.getPrefix == `Lean.Parser.Level
        || k == ``Lean.Parser.Term.structInstLVal || k == ``Lean.Parser.Command.docComment
        || k == ``Lean.Parser.Term.attributes then
      pure ()
    else if k == ``Lean.binderIdent || k == `Lean.Parser.Term.binderIdent then
      bindIdents stx
    else if binderKinds.contains k then
      bindIdents (args.getD 1 .missing)
      walkArgs (args.extract 2 args.size)
    else if k == ``Lean.Parser.Term.forall then
      -- `∀ x y (z : T), body`: plain identifiers and holes are binders
      for b in (args.getD 1 .missing).getArgs do
        if b.isIdent then addLocalName b.getId else walk b
      walkArgs (args.extract 2 args.size)
    else if k == `«term{_:_//_}» then
      -- `{x : T // p x}`
      bindIdents (args.getD 1 .missing)
      walkArgs (args.extract 2 args.size)
    else if k == ``Lean.Parser.Term.structInstField then
      -- `field x y := v`: the binders after the field name are local
      let rest := (args.getD 1 .missing)
      if rest.getNumArgs > 0 && rest[0].getKind == nullKind then
        for b in rest[0].getArgs do walkFunBinder b
        walkArgs (rest.getArgs.extract 1 rest.getNumArgs)
      else walk rest
    else if k == ``Lean.Parser.Term.basicFun then
      for b in (args.getD 0 .missing).getArgs do walkFunBinder b
      walkArgs (args.extract 1 args.size)
    else if k == ``Lean.Parser.Term.letId || k == `Lean.Parser.Term.haveId
        || k == ``Lean.Parser.Tactic.rcasesPat.one || k == ``Lean.Parser.Term.namedPattern then
      bindIdents stx
    else if k == ``Lean.Parser.Tactic.intro || k == ``Lean.Parser.Tactic.intros
        || k == ``Lean.Parser.Tactic.renameI || k == `Lean.Parser.Tactic.introv then
      bindIdents stx
    else if k == ``Lean.Parser.Tactic.location then
      bindIdents stx (introduce := false)
    else if k == ``Lean.Parser.Tactic.inductionAlt then
      walkInductionAlt stx
    else if k == ``Lean.Parser.Term.matchAlt then
      walkMatchAlt stx
    else if k == ``Lean.Parser.Command.ctor || k == ``Lean.Parser.Command.structSimpleBinder
        || k == ``Lean.Parser.Command.structExplicitBinder || k == ``Lean.Parser.Command.structImplicitBinder
        || k == ``Lean.Parser.Command.structInstBinder || k == ``Lean.Parser.Command.structCtor then
      -- constructor / field names are declarations, not references
      for a in args do
        if !a.isIdent && !(a.getKind == nullKind && a.getArgs.all (·.isIdent)) then walk a
    else if k == ``Lean.Parser.Term.proj then
      walk (args.getD 0 .missing)
    else if k == ``Lean.Parser.Term.namedArgument then
      walkArgs (args.extract 3 args.size)
    else if k == ``Lean.Parser.Tactic.generalize then
      for g in collectKinds stx ``Lean.Parser.Tactic.generalizeArg do
        bindIdents g[0]; walk g[1]; bindIdents g[3]
    else if letDeclKinds.contains k then
      walkLetDecl stx
    else if k == ``Lean.Parser.Term.sufficesDecl then
      let name? ← if (args.getD 0 .missing).getNumArgs > 0 then some <$> textOf (args.getD 0 .missing)[0] else pure none
      bindIdents (args.getD 0 .missing)
      addAssertion "suffices" name? (some (← textOf (args.getD 1 .missing))) (← lineOf stx)
      walk (args.getD 1 .missing)
      blockOfTerm "suffices" name? #[] (args.getD 2 .missing)
    else if k == ``Lean.Parser.Term.byTactic || k == ``Lean.Parser.Term.byTactic' then
      let ctx := (← read).kw.getD "by"
      blockOfSeq (if ctx == "by" then "by" else s!"{ctx}_by") none #[] (args.getD 1 .missing)
    else if tacticSeqKinds.contains k then
      blockOfSeq "seq" none #[] stx
    else if k == ``Lean.calcSteps then
      walkCalc stx
    else if k == ``Lean.Parser.Term.match || k == ``Lean.Parser.Tactic.match then
      for d in collectKinds stx ``Lean.Parser.Term.matchDiscr do
        addTarget (← textOf d)
        bindIdents d[0]
        walk d[1]
      for a in args do
        if a.getKind != nullKind || (a.getArgs.all (·.getKind != ``Lean.Parser.Term.matchDiscr)) then
          walk a
    else if k == ``Lean.Parser.Term.show then
      addAssertion "show" none (some (← textOf (args.getD 1 .missing))) (← lineOf stx)
      walkArgs args
    else
      let kw := match args[0]? with
        | some (.atom _ v) => let v := v.trimAscii.copy; if assertionKeywords.contains v then some v else none
        | _ => none
      match kw with
      | some kw => withReader (fun c => { c with kw := some kw }) (walkArgs args)
      | none => walkArgs args

partial def walkFunBinder (b : Syntax) : WM Unit := do
  let k := b.getKind
  if b.isIdent then addLocalName b.getId
  else if k == ``Lean.Parser.Term.typeAscription then
    -- `(x y : T)`
    bindIdents b[1]; walkArgs (b.getArgs.extract 2 b.getNumArgs)
  else if k == ``Lean.Parser.Term.hole then pure ()
  else if binderKinds.contains k || k == ``Lean.Parser.Term.funBinder then walk b
  else if k == ``Lean.Parser.Term.anonymousCtor || k == ``Lean.Parser.Term.paren
      || k == ``Lean.Parser.Term.tuple then
    addPatternIdents b
  else walk b

partial def walkLetDecl (d : Syntax) : WM Unit := do
  let kw := (← read).kw.getD "let"
  let k := d.getKind
  let line ← lineOf d
  if k == ``Lean.Parser.Term.letPatDecl || k == `Lean.Parser.Term.havePatDecl then
    let pat := d[0]
    addPatternIdents pat
    addAssertion kw (some (← textOf pat)) (← typeOfOptType d[1]) line
    walkArgs (d.getArgs.extract 1 d.getNumArgs)
  else
    -- letIdDecl / letEqnsDecl: [letId/haveId, binders, optType, (":=" val | alts)]
    let idStx := d[0]
    let nm ← do
      let ids := collectIdents idStx
      if let some i := ids[0]? then pure (nameStr i.getId) else
        let t ← textOf idStx
        pure (if t.isEmpty then "this" else t)
    addLocalName nm.toName
    let ty? ← typeOfOptType d[2]
    addAssertion kw (some nm) ty? line
    -- binders and type are walked normally; the value may contain a nested `by` block
    walk d[1]; walk d[2]
    withReader (fun c => { c with kw := some kw }) do
      walkArgs (d.getArgs.extract 3 d.getNumArgs)

partial def walkInductionAlt (alt : Syntax) : WM Unit := do
  -- [lhs+ , "=>", rhs]
  let mut labels := #[]
  let mut vars := #[]
  for lhs in alt[0].getArgs do
    if lhs.getKind == ``Lean.Parser.Tactic.inductionAltLHS then
      labels := labels.push (← textOf lhs[1])
      for v in collectIdents lhs[2] do
        vars := vars.push (nameStr v.getId); addLocalName v.getId
  let line ← lineOf alt
  let rhs? := (alt.getArgs.extract 1 alt.getNumArgs).findSome? (findKind? · ``Lean.Parser.Tactic.tacticSeq)
  if let some rhs := rhs? then
    blockOfSeq "alt" (some (" | ".intercalate labels.toList)) vars rhs
  else
    pushBlock (mkBlock "alt" (some (" | ".intercalate labels.toList)) vars line #[])

partial def walkMatchAlt (alt : Syntax) : WM Unit := do
  -- ["|", patterns, "=>", rhs]
  let pats := alt[1]
  addPatternIdents pats
  let label ← textOf pats
  let vars := (collectIdents pats).map (nameStr ·.getId)
  blockOfTerm "match_alt" (some label) vars alt[3]

partial def walkCalc (steps : Syntax) : WM Unit := do
  -- calcFirstStep: [term, (":=" proof)?] ; calcStep: [term, ":=", proof]
  let all := #[steps[0]] ++ steps[1].getArgs
  for s in all do
    let rel := s[0]
    walk rel
    let relText ← textOf rel
    let proof := if s.getKind == ``Lean.calcFirstStep then s[1][1] else s[2]
    blockOfTerm "calc_step" (some (shorten relText 120)) #[] proof

end

/-! ## Declarations -/

def binderKindName (k : SyntaxNodeKind) : String :=
  if k == ``Lean.Parser.Term.explicitBinder then "explicit"
  else if k == ``Lean.Parser.Term.implicitBinder then "implicit"
  else if k == ``Lean.Parser.Term.strictImplicitBinder then "strict_implicit"
  else if k == ``Lean.Parser.Term.instBinder then "instance"
  else "explicit"

def structFieldKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.structSimpleBinder, ``Lean.Parser.Command.structExplicitBinder,
   ``Lean.Parser.Command.structImplicitBinder, ``Lean.Parser.Command.structInstBinder]

/-- Field-name identifiers of a structure/class declaration. -/
def structFieldIdents (decl : Syntax) : Array Syntax :=
  structFieldKinds.toArray.flatMap fun fk => (collectKinds decl fk).flatMap fun f =>
    f.getArgs.filter (·.isIdent) ++
      (f.getArgs.filter (·.getKind == nullKind)).flatMap (·.getArgs.filter (·.isIdent))

def binderJson (src : Src) (b : Syntax) : Json :=
  let k := b.getKind
  let names :=
    if binderKinds.contains k then (collectIdents b[1]).map (nameStr ·.getId)
    else (collectIdents b).map (nameStr ·.getId)
  let type? : Option String :=
    if k == ``Lean.Parser.Term.instBinder then some (src.text b[2])
    else if binderKinds.contains k then
      if b[2].getNumArgs > 1 then some (src.text b[2][1]) else none
    else none
  Json.mkObj [("binder", binderKindName k), ("names", toJson names), ("type", toJson type?),
    ("text", src.text b)]

def declKindName (decl : Syntax) : String :=
  let k := decl.getKind
  if k == ``Lean.Parser.Command.theorem then "theorem"
  else if k == ``Lean.Parser.Command.definition then "def"
  else if k == ``Lean.Parser.Command.abbrev then "abbrev"
  else if k == ``Lean.Parser.Command.instance then "instance"
  else if k == ``Lean.Parser.Command.example then "example"
  else if k == ``Lean.Parser.Command.opaque then "opaque"
  else if k == ``Lean.Parser.Command.axiom then "axiom"
  else if k == ``Lean.Parser.Command.inductive then "inductive"
  else if k == ``Lean.Parser.Command.classInductive then "class inductive"
  else if k == ``Lean.Parser.Command.structure then
    if (firstAtom? decl[0]).map (·.trimAscii.copy) == some "class" then "class" else "structure"
  else if k == `LeanExtract.Compat.irreducibleDef then "def"
  else (firstAtom? decl).getD (nameStr k)

structure ScopeInfo where
  ns : Name
  opens : Array Name
  vars : Array Json

def modifiersJson (src : Src) (mods : Syntax) : Json × Option String := Id.run do
  let mut doc : Option String := none
  let mut attrs : Array String := #[]
  let mut flags : Array String := #[]
  if let some d := findKind? mods ``Lean.Parser.Command.docComment then
    doc := some (src.text d)
  if let some a := findKind? mods ``Lean.Parser.Term.attributes then
    for inst in a[1].getArgs do
      if inst.getKind == ``Lean.Parser.Term.attrInstance then attrs := attrs.push (src.text inst)
  for i in [2:mods.getNumArgs] do
    if let some v := firstAtom? mods[i] then flags := flags.push v.trimAscii.copy
  (Json.mkObj [("attributes", toJson attrs), ("flags", toJson flags)], doc)

/-- Extract the record for one declaration. `decl` is the kind-specific node. -/
def declarationJson (src : Src) (scope : ScopeInfo) (cmd mods decl : Syntax)
    (parseError? : Option String) (autoImplicit? : Option Bool := none) : Json × Array Json := Id.run do
  let kind := declKindName decl
  let declId? := childOfKind? decl [``Lean.Parser.Command.declId]
  let shortName? : Option Name := declId?.map (·[0].getId) |>.filter (!·.isAnonymous)
  let fullName? : Option Name := shortName?.map fun n =>
    match n.components with
    | `_root_ :: rest => rest.foldl (· ++ ·) .anonymous
    | _ => scope.ns ++ n
  let sig? := childOfKind? decl [``Lean.Parser.Command.declSig, ``Lean.Parser.Command.optDeclSig]
  -- binders (structures keep them directly on the node in older versions)
  let binders : Array Syntax := match sig? with
    | some sig => sig[0].getArgs
    | none => #[]
  let type? : Option Syntax := sig?.bind fun sig => (findKind? sig[1] ``Lean.Parser.Term.typeSpec).map (·[1])
  let val? := childOfKind? decl [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns,
    ``Lean.Parser.Command.whereStructInst]
  let (modsJ, doc) := modifiersJson src mods
  -- Statement walk: binders + type (+ structure fields / constructors)
  let ctx : WCtx := { src }
  let isStruct := kind == "structure" || kind == "class"
  let stmtNodes : Array Syntax := Id.run do
    let mut ns := binders
    if let some t := type? then ns := ns.push t
    -- structures / inductives: everything after the signature except bodies
    if isStruct || kind == "inductive" || kind == "class inductive" then
      for a in decl.getArgs do
        if a.getKind != ``Lean.Parser.Command.declId && some a != sig? then ns := ns.push a
    return ns
  let fieldNames : Array Name := if isStruct then (structFieldIdents decl).map (·.getId) else #[]
  let (_, st1) := (walkArgs stmtNodes |>.run ctx).run { locals := fieldNames }
  -- Body walk
  let initLocals := st1.locals
  let (proof?, st2) := Id.run do
    match val? with
    | none => (none, ({ locals := initLocals } : WState))
    | some v =>
      let act : WM Json := do
        if v.getKind == ``Lean.Parser.Command.declValSimple then
          let body := v[1]
          let main ←
            if body.getKind == ``Lean.Parser.Term.byTactic then do
              let steps ← seqSteps body[1]
              pure (Json.mkObj [("mode", "tactic"), ("steps", toJson steps)])
            else do
              let s ← termStep body
              pure (Json.mkObj [("mode", "term"), ("steps", toJson #[s])])
          -- termination hints and `where` declarations (their refs land in `proof_refs`)
          walkArgs (v.getArgs.extract 2 v.getNumArgs)
          return main
        else
          let s ← termStep v
          return Json.mkObj [("mode", if v.getKind == ``Lean.Parser.Command.declValEqns then "equations" else "structure_instance"),
            ("steps", toJson #[s])]
      let (j, st) := (act.run ctx).run { locals := initLocals }
      (some j, st)
  -- Auxiliary names: constructors, structure fields
  let mut aux : Array Json := #[]
  if let some full := fullName? then
    let auxJson (n : Name) (k : String) : Json :=
      Json.mkObj [("name", nameStr (full ++ n)), ("kind", k), ("parent", nameStr full)]
    for c in collectKinds decl ``Lean.Parser.Command.ctor do
      if let some id := c.getArgs.find? (·.isIdent) then aux := aux.push (auxJson id.getId "constructor")
    for id in structFieldIdents decl do aux := aux.push (auxJson id.getId "field")
    if let some ctor := findKind? decl ``Lean.Parser.Command.structCtor then
      aux := aux.push (auxJson ctor[1].getId "constructor")
    else if isStruct then
      aux := aux.push (auxJson `mk "constructor")
  let refsJson (rs : Array Ref) : Json := toJson (rs.map fun r => Json.mkObj [("name", nameStr r.name), ("line", r.line)])
  let j := Json.mkObj [
    ("kind", kind),
    ("name", toJson (fullName?.map nameStr)),
    ("namespace", nameStr scope.ns),
    ("opens", toJson (scope.opens.map nameStr)),
    ("start_line", (src.startLine? cmd).getD 0),
    ("end_line", (src.endLine? cmd).getD 0),
    ("doc", toJson doc),
    ("modifiers", modsJ),
    ("signature", src.textSpan (binders ++ (type?.toArray))),
    ("statement", toJson (type?.map src.text)),
    ("parameters", toJson (binders.map (binderJson src))),
    ("context_variables", toJson scope.vars),
    ("statement_refs", refsJson st1.allRefs),
    ("proof_refs", refsJson st2.allRefs),
    ("locals", toJson (st2.locals.map nameStr)),
    ("pattern_idents", toJson ((st1.patternIdents ++ st2.patternIdents).map nameStr)),
    ("proof", toJson proof?),
    ("source", src.text cmd),
    ("auto_implicit", toJson autoImplicit?),
    ("parse_status", if parseError?.isSome then "partial" else "ok"),
    ("parse_error", toJson parseError?)]
  (j, aux)

end LeanExtract
