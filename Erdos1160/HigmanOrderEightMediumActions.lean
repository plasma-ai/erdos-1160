module

public import Erdos1160.BinaryArraySupport
public import Erdos1160.HigmanBinaryRankBoundedArrays
public import Erdos1160.HigmanJointTwoScalarCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Both scalar arrays have rank at most three and one has a nonzero column
beyond the leading diagonal. -/
def HasOrderEightExteriorActions {d k : ℕ} (r : ℕ) (A B : Fin d → Fin k → ZMod 2) : Prop :=
  HasBinaryArrayRankAtMost 3 A ∧ HasBinaryArrayRankAtMost 3 B ∧
    ((∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ A i j = 1) ∨
      (∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ B i j = 1))

/-- Two scalar arrays supported in the same leading rectangle. -/
def HasOrderEightSupportedActions {d k : ℕ} (a b : ℕ) (A B : Fin d → Fin k → ZMod 2) : Prop :=
  HasBinaryArraySupport a b A ∧ HasBinaryArraySupport a b B

private theorem card_arrayPair_le {X : Type*} [Finite X] {P : X → X → Prop} {Q : X → Prop}
    (h : ∀ A B, P A B → Q A ∧ Q B) {a : ℕ} (hQ : Nat.card {A // Q A} ≤ 2 ^ a) :
    Nat.card {A : X × X // P A.1 A.2} ≤ 2 ^ (a + a) := by
  let f (A : {A : X × X // P A.1 A.2}) : {A // Q A} × {A // Q A} :=
    (⟨A.val.1, (h _ _ A.property).1⟩, ⟨A.val.2, (h _ _ A.property).2⟩)
  have hf : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun c => c.1.val) he) (congrArg (fun c => c.2.val) he)
  calc
    _ ≤ Nat.card ({A // Q A} × {A // Q A}) := Nat.card_le_card_of_injective f hf
    _ ≤ 2 ^ a * 2 ^ a := by rw [Nat.card_prod]; exact Nat.mul_le_mul hQ hQ
    _ = _ := (pow_add _ _ _).symm

/-- Counting both scalar arrays uses at most six bits per upper coordinate. -/
theorem card_orderEightExteriorActions_le (d k r : ℕ) :
    Nat.card {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) //
      HasOrderEightExteriorActions r A.1 A.2} ≤ 2 ^ (6 * (d + k)) := by
  have h := card_arrayPair_le (P := HasOrderEightExteriorActions (d := d) (k := k) r)
    (Q := HasBinaryArrayRankAtMost 3) (fun _ _ h => ⟨h.1, h.2.1⟩)
    (card_binaryRankBoundedArray_le 3 d k)
  simpa only [show 3 * (d + k) + 3 * (d + k) = 6 * (d + k) by omega] using h

/-- Two arrays supported in a rectangle use two bits per entry. -/
theorem card_orderEightSupportedActions_le {d k a b : ℕ} (ha : a ≤ d) (hb : b ≤ k) :
    Nat.card {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) //
      HasOrderEightSupportedActions a b A.1 A.2} ≤ 2 ^ (2 * (a * b)) := by
  have h := card_arrayPair_le (P := HasOrderEightSupportedActions (d := d) (k := k) a b)
    (Q := HasBinaryArraySupport a b) (fun _ _ h => h) (card_binaryArrays_with_support_le ha hb)
  simpa only [two_mul] using h

/-- The other two scalar arrays are supported on the leading columns or one
has an exterior column. -/
theorem orderEightExteriorOrSupported {d k r : ℕ} {A B : Fin d → Fin k → ZMod 2}
    (hA : HasBinaryArrayRankAtMost 3 A) (hB : HasBinaryArrayRankAtMost 3 B) :
    HasOrderEightExteriorActions r A B ∨ HasOrderEightSupportedActions d r A B := by
  by_cases h : (∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ A i j = 1) ∨
      (∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ B i j = 1)
  · exact Or.inl ⟨hA, hB, h⟩
  right
  have hzero (a : ZMod 2) : a ≠ 1 → a = 0 := by
    have hh : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide +kernel
    exact hh a
  constructor
  · intro i j hij
    have hj := hij.resolve_left (Nat.not_le_of_gt i.isLt)
    exact hzero _ fun h1 => h (Or.inl ⟨i, j, hj, h1⟩)
  · intro i j hij
    have hj := hij.resolve_left (Nat.not_le_of_gt i.isLt)
    exact hzero _ fun h1 => h (Or.inr ⟨i, j, hj, h1⟩)

/-- For exterior action pairs, one of the two extra Jacobi maps has the
exterior-column rank saving. -/
theorem orderEightExteriorActions_jacobiRank {d k r : ℕ} (hk : r ≤ k)
    {A B : Fin d → Fin k → ZMod 2} (h : HasOrderEightExteriorActions r A B) :
    (d - 1).choose 2 ≤ Module.finrank (ZMod 2) ((jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
      (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range ∨
    (d - 1).choose 2 ≤ Module.finrank (ZMod 2) ((jacobiCoefficientMap (scalarArrayPairing B)).domRestrict
      (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range := by
  rcases h.2.2 with ⟨i, j, hj, hij⟩ | ⟨i, j, hj, hij⟩
  · exact Or.inl (choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
      (scalarArrayPairing A) i j hj (by simpa only [scalarArrayPairing_apply_single] using hij))
  · exact Or.inr (choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
      (scalarArrayPairing B) i j hj (by simpa only [scalarArrayPairing_apply_single] using hij))

end Erdos1160.Higman
