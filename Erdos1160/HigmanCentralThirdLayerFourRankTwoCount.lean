module

public import Erdos1160.HigmanThirdLayerTwoScalarCount
public import Erdos1160.HigmanBinaryRankTwoArrays

import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Two normalized active rows in the first action and rank at most two in
the second action leave one Jacobi-constrained coefficient family. -/
def RankTwoFourRelators {d k : ℕ} (hk : 2 ≤ k) (c : CentralThirdLayerRelatorData d k 2) : Prop :=
  DiagonalTwoScalarRelators hk c ∧ HasBinaryArrayRankAtMostTwo (fun i j => c.action i j 1)

/-- Groups admitting a chart with the prescribed two rank-two action bounds. -/
def HasRankTwoFourChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 2, RankTwoFourRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev RankTwoFourCode {d k : ℕ} (hk : 2 ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
    (Idx d → Fin 2 → ZMod 2) × (Fin k → Fin 2 → ZMod 2) ×
      {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A}

private theorem card_rankTwoFourCode_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card (RankTwoFourCode (d := d) hk) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k + 2 * (d + k) - (d - 2) ^ 2) := by
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - 2).choose 3
  let F := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A}
  have hS : S ≤ k * D := by
    have h := finrank_ker_diagonalJacobi_add_choose (d := d) hd hk
    dsimp [D, S]
    omega
  have hmono : (d - 2) ^ 2 ≤ S := sq_sub_two_le_jacobi_saving le_rfl hd
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ 2) ^ D * ((2 ^ 2) ^ k * Nat.card F)) := by
      simp only [RankTwoFourCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, card_ker_diagonalJacobi hd hk, D, S, F]
    _ ≤ 2 ^ (k * D - S) * ((2 ^ 2) ^ D * ((2 ^ 2) ^ k * 2 ^ (2 * (d + k)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (card_binaryRankAtMostTwoArray_le d k)))
    _ = 2 ^ ((k + 2) * D + 2 * k + 2 * (d + k) - S) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      rw [Nat.add_mul]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hmono _)

/-- Counts for normalized rank-two charts save a quadratic term while
charging only the factors of the second scalar action. -/
theorem gWith_rankTwoFourChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasRankTwoFourChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k + 2 * (d + k) - (d - 2) ^ 2) := by
  let X := {c : CentralThirdLayerRelatorData d k 2 // RankTwoFourRelators hk c}
  let e (c : X) : RankTwoFourCode (d := d) hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.1.2⟩, (fun p => (c.val.coeff p).2),
      c.val.lowerSquare, ⟨fun i j => c.val.action i j 1, c.property.2⟩)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : RankTwoFourCode (d := d) hk => c.1.val) hab
    have hsnd := congrArg (fun c : RankTwoFourCode (d := d) hk => c.2.1) hab
    have hlow := congrArg (fun c : RankTwoFourCode (d := d) hk => c.2.2.1) hab
    have hfree := congrArg (fun c : RankTwoFourCode (d := d) hk => c.2.2.2.val) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := by
      funext i j l
      fin_cases l
      · exact (a.property.1.1 i j).trans (b.property.1.1 i j).symm
      · exact congrFun (congrFun hfree i) j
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
  exact (gWith_centralThirdLayerChart_le (RankTwoFourRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_rankTwoFourCode_le hd hk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankTwoFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankTwoFourChart_le
