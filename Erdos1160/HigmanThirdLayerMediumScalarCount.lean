module

public import Erdos1160.HigmanThirdLayerFirstScalarCount
public import Erdos1160.HigmanBinaryRankBoundedArrays

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- Normalize the first scalar action and bound the ranks of the other two. -/
def MediumRankThreeScalarRelators {d k r : ℕ} (hk : r ≤ k)
    (c : CentralThirdLayerRelatorData d k 3) : Prop :=
  DiagonalThreeScalarRelators hk c ∧
    HasBinaryArrayRankAtMost 3 (fun i j => c.action i j 1) ∧
    HasBinaryArrayRankAtMost 3 (fun i j => c.action i j 2)

/-- Groups admitting these three-scalar charts at a fixed first scalar rank. -/
def HasDiagonalMediumRankThreeScalarChart {k r : ℕ} (d : ℕ) (hk : r ≤ k)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 3,
    MediumRankThreeScalarRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev RankThreeBinaryArray (d k : ℕ) :=
  {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost 3 A}

private abbrev MediumRankThreeScalarCode {d k r : ℕ} (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
    (Idx d → Fin 3 → ZMod 2) × (Fin k → Fin 3 → ZMod 2) ×
      (RankThreeBinaryArray d k × RankThreeBinaryArray d k)

private theorem card_mediumRankThreeScalarCode_le {d k r : ℕ} (h₂ : 2 ≤ r)
    (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card (MediumRankThreeScalarCode (d := d) hk) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 6 * (d + k) - (d - 2) ^ 2) := by
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  let A := Nat.card (RankThreeBinaryArray d k)
  have hS : S ≤ k * D := by
    have h := finrank_ker_diagonalJacobi_add_choose hd hk
    dsimp only [D, S]
    omega
  have hA : A ≤ 2 ^ (3 * (d + k)) := card_binaryRankBoundedArray_le 3 d k
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ 3) ^ D * ((2 ^ 3) ^ k * (A * A))) := by
      simp only [MediumRankThreeScalarCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, card_ker_diagonalJacobi hd hk, D, S, A]
    _ ≤ 2 ^ (k * D - S) * ((2 ^ 3) ^ D * ((2 ^ 3) ^ k *
        (2 ^ (3 * (d + k)) * 2 ^ (3 * (d + k))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hA)))
    _ = 2 ^ ((k + 3) * D + 3 * k + 6 * (d + k) - S) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      rw [Nat.add_mul k 3 D]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_left (sq_sub_two_le_jacobi_saving h₂ hd) _)

/-- The normalized first action gives the Jacobi saving and each remaining
scalar action costs only the factors of a rank-three array. -/
theorem gWith_diagonalMediumRankThreeScalarChart_le {d k r : ℕ} (h₂ : 2 ≤ r)
    (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalMediumRankThreeScalarChart d hk) (2 ^ ((3 + k) + d)) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 6 * (d + k) - (d - 2) ^ 2) := by
  let X := {c : CentralThirdLayerRelatorData d k 3 // MediumRankThreeScalarRelators hk c}
  let e (c : X) : MediumRankThreeScalarCode (d := d) hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.1.2⟩, (fun p => (c.val.coeff p).2),
      c.val.lowerSquare, ⟨fun i j => c.val.action i j 1, c.property.2.1⟩,
      ⟨fun i j => c.val.action i j 2, c.property.2.2⟩)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : MediumRankThreeScalarCode (d := d) hk => c.1.val) hab
    have hsnd := congrArg (fun c : MediumRankThreeScalarCode (d := d) hk => c.2.1) hab
    have hlow := congrArg (fun c : MediumRankThreeScalarCode (d := d) hk => c.2.2.1) hab
    have hone := congrArg (fun c : MediumRankThreeScalarCode (d := d) hk => c.2.2.2.1.val) hab
    have htwo := congrArg (fun c : MediumRankThreeScalarCode (d := d) hk => c.2.2.2.2.val) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := by
      funext i j l
      fin_cases l
      · exact (a.property.1.1 i j).trans (b.property.1.1 i j).symm
      · exact congrFun (congrFun hone i) j
      · exact congrFun (congrFun htwo i) j
    cases a with
    | mk a ha' =>
      cases b with
      | mk b hb' =>
        cases a
        cases b
        simp only at hc hlow ha
        cases hc
        cases hlow
        cases ha
        rfl
  exact (gWith_centralThirdLayerChart_le (MediumRankThreeScalarRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_mediumRankThreeScalarCode_le h₂ hd hk))

/-- Groups with a normalized first scalar action of rank two or three and
the two remaining scalar actions of rank at most three. -/
def HasMediumRankThreeScalarChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 2 ≤ r ∧ r ≤ 3 ∧ r ≤ d ∧ ∃ hk : r ≤ k, HasDiagonalMediumRankThreeScalarChart d hk G

/-- Count the union of medium-rank three-scalar charts. -/
theorem gWith_mediumRankThreeScalarChart_le (d k : ℕ) :
    gWith (HasMediumRankThreeScalarChart d k) (2 ^ ((3 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 6 * (d + k) - (d - 2) ^ 2) := by
  let I := {r : Fin (d + 1) // 2 ≤ r.val ∧ r.val ≤ 3 ∧ r.val ≤ k}
  let n := 2 ^ ((3 + k) + d)
  let Q (i : I) := HasDiagonalMediumRankThreeScalarChart d i.property.2.2
  let B := 2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 6 * (d + k) - (d - 2) ^ 2)
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  calc
    _ ≤ ∑ i : I, gWith (Q i) n := by
      apply gWith_le_sum_of_order_cover Q
      rintro G _ ⟨r, h₂, h₃, hd, hk, hchart⟩
      exact ⟨⟨⟨r, Nat.lt_succ_of_le hd⟩, h₂, h₃, hk⟩, hchart⟩
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ =>
      gWith_diagonalMediumRankThreeScalarChart_le i.property.1
        (Nat.le_of_lt_succ i.val.isLt) i.property.2.2
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_diagonalMediumRankThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalMediumRankThreeScalarChart_le

/-- info: 'Erdos1160.Higman.gWith_mediumRankThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_mediumRankThreeScalarChart_le
