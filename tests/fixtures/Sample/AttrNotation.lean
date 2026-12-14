/-! Notation created by attributes, `scoped[NS]` and `notation3` (all replayed in importers). -/

namespace Sample.Red.Term

/-- cslib-style attribute that generates the notations `a ⭢βᶠ b` and `a ↠βᶠ b`. -/
@[reduction_sys "βᶠ"]
def FullBeta (a b : Nat) : Prop := a = b

end Sample.Red.Term

scoped[Sample.Dagger] postfix:1024 "†" => Nat.succ

notation3 "∃₃ " (...) ", " r:(scoped p => Exists p) => r

scoped[Sample.Gamma] notation3 "Γ₀(" X ", " U ")" => X + U
