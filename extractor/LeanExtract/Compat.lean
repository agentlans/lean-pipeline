/-
Syntax shims for parsing Mathlib-style source files *without* importing Mathlib.

The extractor never elaborates proofs, so these declarations only need to make the
*parser* accept common Mathlib notation, commands and tactics.  None of them have
any semantics: they exist so that the resulting syntax trees have a sensible shape.

Anything not covered here surfaces as an explicit parse error in the extraction output
(it is never silently guessed).
-/
import Lean

namespace LeanExtract.Compat

open Lean Parser

/-! ## Commands -/

/-- Mathlib's `lemma` (identical to `theorem`). -/
syntax (name := lemmaCmd) declModifiers
  group("lemma " declId ppIndent(declSig) declVal) : command

syntax (name := irreducibleDef) declModifiers
  "irreducible_def " declId ppIndent(optDeclSig) declVal : command

syntax (name := assertNotExists) "assert_not_exists " (ppSpace colGt ident)+ : command
syntax (name := assertNotImported) "assert_not_imported " (ppSpace colGt ident)+ : command
syntax (name := suppressCompilation) "suppress_compilation" : command
syntax (name := initializeSimpsProjections)
  "initialize_simps_projections " ident
  (ppSpace colGt "(" withoutPosition((atomic(ident " → " ident) <|> ("-" ident) <|> ("+" ident) <|> ident),*) ")")? : command
syntax (name := aliasCmd) declModifiers "alias " ident " := " ident : command
syntax (name := aliasIffCmd) declModifiers "alias " "⟨" (ident <|> "_") ", " (ident <|> "_") "⟩" " := " ident : command
syntax (name := setOptionMathlib) "set_option " ident ppSpace "in" : command
syntax (name := variableQuery) "variable? " (ppSpace bracketedBinder)* : command
syntax (name := addDeclDoc) "add_decl_doc " ident : command
syntax (name := registerSimpAttr) "register_simp_attr " ident : command
syntax (name := mkIffOfInductiveProp) "mk_iff_of_inductive_prop " ident ppSpace ident : command
syntax (name := whatsNew) "#whats_new" (ppSpace term)? " in" ppLine command : command
syntax (name := simpCmd) "#simp" (&" only")? (ppSpace "[" withoutPosition((("← " <|> "<- ")? term),*) "]")? " =>"? ppSpace term : command
syntax (name := normNumCmd) "#norm_num" (&" only")? (ppSpace "[" withoutPosition(term,*) "]")? " =>"? ppSpace term : command
syntax (name := deprecatedAlias) "deprecated_alias " ident ident : command
/-- Batteries' `library_note «name» /-- text -/` -/
syntax (name := libraryNote) (docComment)? "library_note " ident (ppSpace docComment)? : command
/-- Batteries' `proof_wanted` (a theorem statement without proof). -/
syntax (name := proofWanted) declModifiers
  group("proof_wanted " declId ppIndent(declSig)) : command
/-- Mathlib's `#adaptation_note /-- note -/` (command, tactic and term forms). -/
syntax (name := adaptationNoteCmd) "#adaptation_note " (docComment)? : command
syntax (name := adaptationNoteTac) "#adaptation_note " (docComment)? : tactic
syntax (name := adaptationNoteTerm) "#adaptation_note " (docComment)? term : term

/-- Mathlib's `scoped[NS] cmd`: `cmd` (a notation or attribute command) scoped to namespace `NS`. -/
syntax (name := scopedNS) (docComment)? (Parser.Term.attributes)?
  "scoped" "[" ident "] " command : command
macro_rules
  | `($[$doc]? $(attr)? scoped[$ns] notation $(prec)? $(n)? $(prio)? $sym* => $t) =>
    `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId)
      $[$doc]? $(attr)? scoped notation $(prec)? $(n)? $(prio)? $sym* => $t)
  | `($[$doc]? $(attr)? scoped[$ns] $mk:prefix $prec $(n)? $(prio)? $sym => $t) =>
    `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId)
      $[$doc]? $(attr)? scoped $mk:prefix $prec $(n)? $(prio)? $sym => $t)
  | `($[$doc]? $(attr)? scoped[$ns] $mk:infix $prec $(n)? $(prio)? $sym => $t) =>
    `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId)
      $[$doc]? $(attr)? scoped $mk:infix $prec $(n)? $(prio)? $sym => $t)
  | `($[$doc]? $(attr)? scoped[$ns] $mk:infixl $prec $(n)? $(prio)? $sym => $t) =>
    `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId)
      $[$doc]? $(attr)? scoped $mk:infixl $prec $(n)? $(prio)? $sym => $t)
  | `($[$doc]? $(attr)? scoped[$ns] $mk:infixr $prec $(n)? $(prio)? $sym => $t) =>
    `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId)
      $[$doc]? $(attr)? scoped $mk:infixr $prec $(n)? $(prio)? $sym => $t)
  | `($[$doc]? $(attr)? scoped[$ns] $mk:postfix $prec $(n)? $(prio)? $sym => $t) =>
    `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId)
      $[$doc]? $(attr)? scoped $mk:postfix $prec $(n)? $(prio)? $sym => $t)

/-! ## Universe / type notation -/

syntax (name := typeStar) "Type*" : term
syntax (name := sortStar) "Sort*" : term

syntax (name := natNotation) "ℕ" : term
syntax (name := intNotation) "ℤ" : term
syntax (name := ratNotation) "ℚ" : term
syntax (name := realNotation) "ℝ" : term
syntax (name := complexNotation) "ℂ" : term
syntax (name := nnrealNotation) "ℝ≥0" : term
syntax (name := ennrealNotation) "ℝ≥0∞" : term
syntax (name := nnratNotation) "ℚ≥0" : term
syntax (name := infinityNotation) "∞" : term
syntax (name := enatNotation) "ℕ∞" : term
syntax:max (name := unitsNotation) term:max "ˣ" : term

/-! ## Order / lattice / set notation -/

syntax:max (name := topNotation) "⊤" : term
syntax:max (name := botNotation) "⊥" : term
syntax:68 (name := supNotation) term:68 " ⊔ " term:69 : term
syntax:69 (name := infNotation) term:69 " ⊓ " term:70 : term
syntax:max (name := complNotation) term:max "ᶜ" : term
syntax:100 (name := symmDiffNotation) term:100 " ∆ " term:101 : term
syntax:81 (name := imageNotation) term:81 " '' " term:82 : term
syntax:80 (name := preimageNotation) term:80 " ⁻¹' " term:81 : term
syntax:82 (name := prodSetNotation) term:83 " ×ˢ " term:82 : term
syntax:max (name := absNotation) atomic("|" noWs) term noWs "|" : term
syntax:max (name := normNotation) "‖" term "‖" : term
syntax:max (name := nnnormNotation) "‖" term "‖₊" : term
syntax:max (name := enormNotation) "‖" term "‖ₑ" : term
syntax:max (name := floorNotation) "⌊" term "⌋" : term
syntax:max (name := ceilNotation) "⌈" term "⌉" : term
syntax:max (name := natFloorNotation) "⌊" term "⌋₊" : term
syntax:max (name := natCeilNotation) "⌈" term "⌉₊" : term
syntax:10000 (name := factorialNotation) term:10000 "!" : term
syntax:max (name := sqrtNotation) "√" term:max : term
syntax:max (name := cardNotation) "#" term:max : term
syntax:max (name := starNotation) term:max "⋆" : term
syntax:max (name := transposeNotation) term:max "ᵀ" : term
syntax:max (name := opNotation) term:max "ᵐᵒᵖ" : term
syntax:max (name := orderDualNotation) term:max "ᵒᵈ" : term
syntax:50 (name := modEqNotation) term:51 atomic(" ≡ " term:51 " [MOD ") term "]" : term
syntax:50 (name := zmodEqNotation) term:51 atomic(" ≡ " term:51 " [ZMOD ") term "]" : term
syntax:50 (name := pmodEqNotation) term:51 atomic(" ≡ " term:51 " [PMOD ") term "]" : term
syntax:50 (name := smodEqNotation) term:51 atomic(" ≡ " term:51 " [SMOD ") term "]" : term
syntax:50 (name := equivNotation) term:51 " ≈ " term:51 : term
syntax:50 (name := isCoprimeNotation) term:51 " ⟂ " term:51 : term
syntax:70 (name := dotProductNotation) term:70 " ⬝ᵥ " term:71 : term
syntax:73 (name := vaddNotation) term:74 " +ᵥ " term:73 : term
syntax:65 (name := vsubNotation) term:66 " -ᵥ " term:66 : term
syntax:100 (name := tensorNotation) term:100 " ⊗ " term:101 : term
syntax:100 (name := tensorProdNotation) term:100 " ⊗[" term "] " term:101 : term
syntax:max (name := vecNotation) "![" withoutPosition(term,*,?) "]" : term
syntax:max (name := matNotation) "!![" withoutPosition(sepBy(term,*,?, ";")) "]" : term
syntax:max (name := lieBracketNotation) "⁅" term ", " term "⁆" : term
/-- Batteries' `l₁ <+~ l₂` (`List.Subperm`) -/
syntax:50 (name := subpermNotation) term:51 " <+~ " term:51 : term
syntax:60 (name := himpNotation) term:61 " ⇨ " term:60 : term
syntax:67 (name := multisetConsNotation) term:68 " ::ₘ " term:67 : term
/-- `⟦a⟧` (`Quotient.mk _ a`) -/
syntax:arg (name := quotientMkNotation) "⟦" term "⟧" : term
/-- Kleene star `l∗` -/
syntax:1024 (name := kstarNotation) term:1024 "∗" : term

/-! ## Binder notation: big operators, set builder, quantifiers -/

syntax extBinderCore := binderIdent ((" : " term) <|> binderPred)?
syntax extBinderParen := "(" extBinderCore ")"
syntax extBinderAny := extBinderCore <|> extBinderParen
syntax extBinders := (ppSpace extBinderAny)+

syntax (name := bigSum) "∑ " extBinders (" with " term)? ", " term:67 : term
syntax (name := bigProd) "∏ " extBinders (" with " term)? ", " term:67 : term
syntax (name := bigSumIn) "∑ᶠ " extBinders ", " term:67 : term
syntax (name := bigProdIn) "∏ᶠ " extBinders ", " term:67 : term
syntax (name := tsumNotation) "∑' " extBinders ", " term:67 : term
syntax (name := tprodNotation) "∏' " extBinders ", " term:67 : term
syntax (name := iUnionNotation) "⋃ " extBinders ", " term:67 : term
syntax (name := iInterNotation) "⋂ " extBinders ", " term:67 : term
syntax (name := iSupNotation) "⨆ " extBinders ", " term:67 : term
syntax (name := directSumNotation) "⨁ " extBinders ", " term:67 : term
syntax (name := iInfNotation) "⨅ " extBinders ", " term:67 : term
syntax:max (name := sUnionNotation) "⋃₀ " term:110 : term
syntax:max (name := sInterNotation) "⋂₀ " term:110 : term
syntax (name := integralNotation) "∫ " extBinders (" in " term)? ", " term:67 (" ∂" term:max)? : term
syntax (name := intervalIntegralNotation) "∫ " extBinders " in " term ".." term ", " term:67 (" ∂" term:max)? : term
syntax (name := lintegralNotation) "∫⁻ " extBinders (" in " term)? ", " term:67 (" ∂" term:max)? : term
syntax:max (name := volumeNotation) "∂" term:max : term
syntax (name := existsUnique) "∃! " extBinders ", " term : term
syntax (name := eventually) "∀ᶠ " extBinders " in " term ", " term : term
syntax (name := frequently) "∃ᶠ " extBinders " in " term ", " term : term
syntax (name := aeAll) "∀ᵐ " extBinders (" ∂" term:max)? ", " term : term
syntax (name := aeExists) "∃ᵐ " extBinders (" ∂" term:max)? ", " term : term
syntax:50 (name := aeEq) term:51 " =ᵐ[" term "] " term:51 : term
syntax:50 (name := aeLE) term:51 " ≤ᵐ[" term "] " term:51 : term
syntax:100 (name := isLittleO) term:101 " =o[" term "] " term:101 : term
syntax:100 (name := isBigO) term:101 " =O[" term "] " term:101 : term
syntax:100 (name := isTheta) term:101 " =Θ[" term "] " term:101 : term
syntax:50 (name := isEquivalent) term:51 " ~[" term "] " term:51 : term
syntax:67 (name := convolutionNotation) term:68 " ⋆[" term ", " term "] " term:68 : term
syntax:25 (name := multilinearNotation) term:26 " [×" term "]→L[" term "] " term:25 : term
syntax:25 (name := multilinearNotation') term:26 " [×" term "]→ₗ[" term "] " term:25 : term
syntax:50 (name := eventuallyEq) term:51 " =ᶠ[" term "] " term:51 : term
syntax:50 (name := eventuallyLE) term:51 " ≤ᶠ[" term "] " term:51 : term
syntax:max (name := nhdsNotation) "𝓝" : term
syntax:max (name := nhdsWithinNotation) "𝓝[" term "] " term:max : term
syntax:max (name := nhdsNeNotation) "𝓝[≠] " term:max : term
syntax:max (name := nhdsGtNotation) "𝓝[>] " term:max : term
syntax:max (name := nhdsLtNotation) "𝓝[<] " term:max : term
syntax:max (name := uniformityNotation) "𝓤" : term
syntax:max (name := filterPrincipal) "𝓟" : term

syntax:35 (name := quotientNotation) term:35 " ⧸ " term:36 : term
syntax:73 (name := mulVecNotation) term:73 " *ᵥ " term:74 : term
syntax:73 (name := vecMulNotation) term:73 " ᵥ* " term:74 : term
syntax:80 (name := linearCompNotation) term:80 " ∘ₗ " term:81 : term
syntax:max (name := coeFunNotation) "(" ("↑" <|> "⇑" <|> "↥") ")" : term
syntax:max (name := congrQuot) "congr(" withoutPosition(term) ")" : term
/-- `R[X]`; `&"X"` avoids a `[X` token, which would break `γ[X := δ]` or `simp [Xi]`. -/
syntax:9000 (name := polynomialNotation) (priority := high + 1)
  term:max noWs "[" noWs &"X" noWs "]" : term
/-- Qq's `Q(α)` and `q(e)` -/
syntax:max (name := qqType) "Q(" term ")" : term
syntax:max (name := qqPattern) "~q(" term ")" : term
syntax:max (name := qqLevel) "ql(" level ")" : term
syntax:max (name := qqExpr) "q(" term (" : " term)? ")" : term
syntax:max (name := typeOfNotation) "type_of% " term:max : term

/-- `{x | p x}`, `{x : α | p x}`, `{x ∈ s | p x}`, `{(x, y) | p}` -/
syntax:max (name := setBuilder) "{ " extBinderAny " | " term " }" : term
syntax:max (name := setBuilderSep) "{ " binderIdent " ∈ " term " | " term " }" : term
/-- Set image builder `{f x y | (x : X) (y : Y)}`, `{A ∨ ¬A | A : α}` (low priority, as in Mathlib,
so that `{x | p x}` keeps parsing as `setBuilder`). -/
syntax:max (name := setImageBuilder) (priority := low) "{ " term " | " extBinders " }" : term
/-- Pattern-matching set builder `{(x, y) | p x y}`, `{(m, n) : ℕ × ℕ | m * n = 12}`. -/
syntax:max (name := patternSetBuilder) (priority := low - 1) "{ " term " | " term " }" : term
syntax:max (name := patternSetBuilderTyped) (priority := low - 1)
  "{ " term " : " term " | " term " }" : term

/-! ## Morphism / structure arrows -/

syntax:25 (name := ringHomNotation) term:26 " →+* " term:25 : term
syntax:25 (name := monoidHomNotation) term:26 " →* " term:25 : term
syntax:25 (name := addMonoidHomNotation) term:26 " →+ " term:25 : term
syntax:25 (name := orderHomNotation) term:26 " →o " term:25 : term
syntax:25 (name := linearMapNotation) term:26 " →ₗ[" term "] " term:25 : term
syntax:25 (name := linearEquivNotation) term:26 " ≃ₗ[" term "] " term:25 : term
syntax:25 (name := contLinearMapNotation) term:26 " →L[" term "] " term:25 : term
syntax:25 (name := algHomNotation) term:26 " →ₐ[" term "] " term:25 : term
syntax:25 (name := algEquivNotation) term:26 " ≃ₐ[" term "] " term:25 : term
syntax:25 (name := equivNotationArrow) term:26 " ≃ " term:25 : term
syntax:25 (name := ringEquivNotation) term:26 " ≃+* " term:25 : term
syntax:25 (name := mulEquivNotation) term:26 " ≃* " term:25 : term
syntax:25 (name := addEquivNotation) term:26 " ≃+ " term:25 : term
syntax:25 (name := orderIsoNotation) term:26 " ≃o " term:25 : term
syntax:25 (name := homeomorphNotation) term:26 " ≃ₜ " term:25 : term
syntax:25 (name := embeddingNotation) term:26 " ↪ " term:25 : term
syntax:25 (name := orderEmbNotation) term:26 " ↪o " term:25 : term
syntax:25 (name := partialFunNotation) term:26 " →. " term:25 : term
syntax:25 (name := finsuppNotation) term:26 " →₀ " term:25 : term
syntax:25 (name := boundedContNotation) term:26 " →ᵇ " term:25 : term
syntax:max (name := ctsMapNotation) "C(" term ", " term ")" : term
syntax:10 (name := categoryHom) term:11 " ⟶ " term:10 : term
syntax:10 (name := categoryIso) term:11 " ≅ " term:10 : term
syntax:26 (name := functorNotation) term:27 " ⥤ " term:26 : term
syntax:100 (name := linEquivTrans) term:100 " ≪≫ₗ " term:101 : term
syntax:100 (name := isoTrans) term:100 " ≪≫ " term:101 : term
syntax:80 (name := compNotation) term:80 " ≫ " term:81 : term
syntax:max (name := piBinder) "Π " extBinders ", " term : term

/-! ## Attributes

Mathlib attributes such as `@[to_additive (attr := simp) "doc"]` or `@[simps!]`. -/

declare_syntax_cat genericAttrArg
syntax (name := gaaNamed) "(" ident " := " withoutPosition((atomic(attr) <|> term),*) ")" : genericAttrArg
syntax (name := gaaTerm) term:max : genericAttrArg
syntax (name := gaaBang) "!" : genericAttrArg
syntax (name := gaaQ) "?" : genericAttrArg
/-- Direction/pattern markers as in `@[grind =]`, `@[simp ←]`, `@[scoped membership =]`
(only symbols that are already tokens, so no new tokens leak into term parsing). -/
syntax (name := gaaSym) ("=" <|> "←" <|> "<-" <|> "→" <|> "↓" <|> "↑" <|> "⇒") : genericAttrArg
/-- Configuration flags as in `@[simps -fullyApplied]`. -/
syntax (name := gaaFlag) ("-" <|> "+") noWs ident : genericAttrArg
/-- Aesop-style rule annotations as in `@[aesop unsafe 50% apply]`. -/
syntax (name := gaaKw) ("unsafe" <|> "%") : genericAttrArg
/-- Doc strings as in `@[to_dual foo /-- doc -/]`. -/
syntax (name := gaaDoc) docComment : genericAttrArg
/-- Mathlib's cross-reference attributes `@[stacks 09FE "comment"]`, `@[kerodon 0001]`, ...
(Mathlib parses the tag with a hand-written parser we cannot load; non-reserved keywords so that
no identifiers are lost). -/
syntax (name := crossRefAttr) (&"stacks" <|> &"kerodon" <|> &"wikidata" <|> &"lmfdb" <|> &"pibase"
  <|> &"dlmf" <|> &"oeis") (ppSpace colGt genericAttrArg)* : attr
syntax (name := genericAttr) (priority := low) ident (ppSpace colGt genericAttrArg)* : attr

/-! ## Tactics

Mathlib tactics are parsed by a deliberately permissive *generic tactic* rule:
a tactic name followed by arguments.  This yields a node whose first child is the
tactic name, which is all the structure extractor needs.  Tactic names that are
keyword tokens in Lean core (and therefore not identifiers) are listed explicitly.
-/

declare_syntax_cat genericTacArg
syntax (name := gtaSimpList) "[" withoutPosition((("← " <|> "<- ")? (term <|> "*") <|> "-" term),*,?) "]" : genericTacArg
syntax (name := gtaTerm) term : genericTacArg
syntax (name := gtaTermArrow) ("← " <|> "<- ") term : genericTacArg
/-- `h : t` / `x := e` arguments. `atomic` + `colGt`: in `(by grind : T)` the ascription must
not be swallowed, so that the tactic falls back to core `grind`. -/
syntax (name := gtaTyped) atomic((" : " <|> " := ") colGt term) : genericTacArg
syntax (name := gtaKw) ("at" <|> "with" <|> "using" <|> "⊢" <|> "*" <|> "only"
  <|> "generalizing" <|> "!" <|> "?" <|> "in" <|> "-" <|> "↑" <|> "from"
  <|> "↦" <|> "unsafe" <|> "%") : genericTacArg
/-- Configuration flags as in `norm_num +decide`, `simp -zeta`. -/
syntax (name := gtaFlag) ("+" <|> "-") noWs ident : genericTacArg
/-- Parenthesised argument lists as in `aesop (add unsafe apply foo) (rule_sets := [bar])`. -/
syntax (name := gtaParen) (priority := low) "(" withoutPosition((ppSpace (genericTacArg <|> "|"))*) ")" : genericTacArg
syntax (name := gtaTacticBlock) "=>" ppSpace tacticSeq : genericTacArg

/-- Catch-all for tactics this extractor does not know (most Mathlib tactics). -/
syntax (name := genericTactic) (priority := low)
  ident (noWs ("!" <|> "?"))? (ppSpace colGt genericTacArg)* : tactic

/-- Mathlib's `use a, b` (commas are not accepted by the generic tactic rule). -/
syntax (name := useTac) ("use" <|> "use!") (Lean.Parser.Tactic.discharger)? (ppSpace colGt term),+ : tactic
syntax (name := existsiTac) "existsi " term,+ : tactic
/-- Batteries' `t <;> [t₁; t₂]`. -/
syntax:1 (name := seqFocus) tactic " <;> " "[" sepBy(tactic, "; ") "]" : tactic

/-- Mathlib's `have h : t` / `suffices h : t` without a proof term (creates a new goal). -/
syntax (name := haveNoVal) "have" (ppSpace colGt binderIdent)? (ppSpace bracketedBinder)* " : " term : tactic
syntax (name := sufficesNoVal) "suffices" (ppSpace colGt binderIdent)? (ppSpace bracketedBinder)* " : " term : tactic

/-- Mathlib's `induction' x with a b ih` -/
syntax (name := inductionPrime) "induction' " term (" using " ident)?
  (" with" (ppSpace colGt binderIdent)+)? (" generalizing" (ppSpace colGt ident)+)? : tactic
/-- Mathlib's `cases' h with a b` -/
syntax (name := casesPrime) "cases' " (atomic(binderIdent " : "))? term (" using " ident)?
  (" with" (ppSpace colGt binderIdent)+)? : tactic

/-! ## `notation3`

Mathlib's `notation3` is elaborated into the plain `syntax` command it would generate (we only
need the parser, never the macro or delaborator). -/

syntax foldKind := &"foldl" <|> &"foldr"
syntax bindersItem := atomic("(" "..." ")")
syntax foldAction := "(" ident ppSpace strLit "*" (precedence)? " => " foldKind
  " (" ident ppSpace ident " => " term ") " term ")"
syntax identOptScoped :=
  ident (notFollowedBy(":" "(" "scoped") precedence)? (":" "(" "scoped " ident " => " term ")")?
syntax notation3Item := strLit <|> bindersItem <|> identOptScoped <|> foldAction
syntax prettyPrintOpt := "(" &"prettyPrint" " := " (&"true" <|> &"false") ")"

syntax (name := notation3) (docComment)? (Parser.Term.attributes)? Term.attrKind
  "notation3" (precedence)? (Command.namedName)? (Command.namedPrio)? (ppSpace prettyPrintOpt)?
  (ppSpace notation3Item)+ " => " term : command

open Lean Elab Command in
/-- The parser part of `notation3`. -/
@[macro LeanExtract.Compat.notation3] def notation3Syntax : Macro := fun stx => do
  let attrKind : TSyntax ``Term.attrKind := ⟨stx[2]⟩
  let prec? : Option (TSyntax ``precedence) := stx[4].getOptional?.map (⟨·⟩)
  let name? : Option (TSyntax ``namedName) := stx[5].getOptional?.map (⟨·⟩)
  let prio? : Option (TSyntax ``namedPrio) := stx[6].getOptional?.map (⟨·⟩)
  let mut args : Array (TSyntax `stx) := #[]
  for item in stx[8].getArgs do
    let it := item[0]
    if it.isStrLit?.isSome then
      args := args.push (← `(stx| $(⟨it⟩):str))
    else if it.getKind == ``bindersItem then
      args := args.push (← `(stx| LeanExtract.Compat.extBinders))
    else if it.getKind == ``foldAction then
      let sep : TSyntax `str := ⟨it[2]⟩
      let p? : Option (TSyntax ``precedence) := it[4].getOptional?.map (⟨·⟩)
      args := args.push (← `(stx| sepBy(term $[$p?]?, $sep)))
    else if it.getKind == ``identOptScoped then
      let p? : Option (TSyntax ``precedence) :=
        it[1].getArgs.find? (·.getKind == ``precedence) |>.map (⟨·⟩)
      args := args.push (← `(stx| term $[$p?]?))
    else Macro.throwUnsupported
  `($attrKind:attrKind syntax $[$prec?]? $[$name?]? $[$prio?]? $[$args]* : term)

/-- `scoped[NS] notation3 ...` -/
@[macro LeanExtract.Compat.scopedNS] def scopedNotation3 : Macro := fun stx => do
  let cmd := stx[6]
  unless cmd.getKind == Name.mkStr `LeanExtract.Compat "notation3" do Macro.throwUnsupported
  let ns := stx[4]
  let kind ← `(Term.attrKind| scoped)
  -- outer doc comment / attributes take the place of the inner (absent) ones
  let cmd := if stx[0].getNumArgs > 0 then cmd.setArg 0 stx[0] else cmd
  let cmd := if stx[1].getNumArgs > 0 then cmd.setArg 1 stx[1] else cmd
  `(with_weak_namespace $(mkIdentFrom ns <| rootNamespace ++ ns.getId) $(⟨cmd.setArg 2 kind⟩))

end LeanExtract.Compat

/-! ## Batteries' extended binders

Mathlib's own syntax refers to these by name (`open Batteries.ExtendedBinder`), so they must exist
under Batteries' names (parser only). -/

namespace Batteries.ExtendedBinder
open Lean

syntax extBinder := binderIdent ((" : " term) <|> binderPred)?
syntax extBinderParenthesized := " (" extBinder ")"
syntax extBinderCollection := extBinderParenthesized*
syntax extBinders := (ppSpace extBinder) <|> extBinderCollection
syntax "∃ᵉ" extBinders ", " term : term
syntax "∀ᵉ" extBinders ", " term : term

end Batteries.ExtendedBinder

/-! ## Mathlib's superscript and subscript parsers

`syntax ... subscriptTerm` (e.g. `⦋m⦌ₙ`) and `superscriptTerm` (e.g. `ℂⁿ`) refer to hand-written
Mathlib parsers. These stand-ins consume a run of superscript (subscript) characters as one atom. -/

namespace Mathlib.Tactic
open Lean Parser

def superscriptChars : String :=
  "⁰¹²³⁴⁵⁶⁷⁸⁹ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾꟴᴿᵀᵁⱽᵂᵝᵞᵟᵋᶿᶥᶹᵠᵡ⁺⁻⁼⁽⁾"
def subscriptChars : String :=
  "₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘꞯʀꜱᴛᴜᴠᴡʏᴢᵦᵧᵨᵩᵪ₊₋₌₍₎"

def scriptRun (kind : SyntaxNodeKind) (chars name : String) : Parser :=
  -- as in Mathlib, every script character is a token (so that the token function accepts it)
  let toks := chars.toList.map toString
  { fn := nodeFn kind (rawFn (takeWhile1Fn (fun c => chars.contains c) name) (trailingWs := true)),
    info := { firstTokens := .tokens toks, collectTokens := (toks ++ ·) } }

-- never pretty-printed; these only satisfy the parser attribute hooks
@[combinator_formatter scriptRun]
def scriptRun.formatter (_k : SyntaxNodeKind) (_chars _name : String) : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer scriptRun]
def scriptRun.parenthesizer (_k : SyntaxNodeKind) (_chars _name : String) : PrettyPrinter.Parenthesizer := pure ()

@[run_parser_attribute_hooks] def superscriptTerm : Parser := scriptRun `Mathlib.Tactic.superscriptTerm superscriptChars "superscript"
@[run_parser_attribute_hooks] def subscriptTerm : Parser := scriptRun `Mathlib.Tactic.subscriptTerm subscriptChars "subscript"
def superscript (_p : Parser) : Parser := superscriptTerm
def subscript (_p : Parser) : Parser := subscriptTerm

end Mathlib.Tactic
