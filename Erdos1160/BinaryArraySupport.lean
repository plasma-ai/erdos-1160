module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The entries outside the first rows and columns are zero. -/
def HasBinaryArraySupport {d k : ℕ} (a b : ℕ) (A : Fin d → Fin k → ZMod 2) : Prop :=
  ∀ i j, a ≤ i.val ∨ b ≤ j.val → A i j = 0

/-- The supported arrays are determined by the entries of the selected rectangle. -/
theorem card_binaryArrays_with_support_le {d k a b : ℕ} (ha : a ≤ d) (hb : b ≤ k) :
    Nat.card {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport a b A} ≤ 2 ^ (a * b) := by
  let X := {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport a b A}
  let e (A : X) (i : Fin a) (j : Fin b) : ZMod 2 := A.val (Fin.castLE ha i) (Fin.castLE hb j)
  have he : Function.Injective e := by
    intro A B h
    apply Subtype.ext
    funext i j
    by_cases hi : i.val < a
    · by_cases hj : j.val < b
      · exact congrFun (congrFun h ⟨i.val, hi⟩) ⟨j.val, hj⟩
      · rw [A.property i j (Or.inr (Nat.le_of_not_gt hj)), B.property i j (Or.inr (Nat.le_of_not_gt hj))]
    · rw [A.property i j (Or.inl (Nat.le_of_not_gt hi)), B.property i j (Or.inl (Nat.le_of_not_gt hi))]
  calc
    _ ≤ Nat.card (Fin a → Fin b → ZMod 2) := Nat.card_le_card_of_injective e he
    _ = _ := by rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul, Nat.mul_comm]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_binaryArrays_with_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binaryArrays_with_support_le
