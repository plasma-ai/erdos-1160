module

public import Erdos1160.HigmanNoncentralThirdLayerFourChart
public import Erdos1160.HigmanNoncentralThirdLayerFourArithmetic
public import Erdos1160.HigmanJacobiRank

import Erdos1160.HigmanJacobiProfile
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private abbrev StrictLowerPair (k : ℕ) := {p : Idx k // p.val.1 < p.val.2}

private theorem card_strictLowerPair (k : ℕ) : Nat.card (StrictLowerPair k) = k.choose 2 := by
  classical
  let P := fun p : Idx k => p.val.1 < p.val.2
  let e : {p : Idx k // ¬ P p} ≃ Fin k :=
    { toFun := fun p => p.val.val.1
      invFun := fun i => ⟨⟨(i, i), le_rfl⟩, lt_irrefl i⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
        (p.val.property.antisymm (le_of_not_gt p.property))))
      right_inv := fun _ => rfl }
  have h := Nat.card_congr (Equiv.sumCompl P)
  have hc : (k + 1).choose 2 = k * (k + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [Nat.card_sum, Nat.card_congr e, Nat.card_fin, Nat.card_eq_fintype_card (α := Idx k),
    card_idx, ← hc, Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm k] at h
  exact Nat.add_right_cancel h

/-- The quotient by the central involution supplies a normalized scalar action
and Jacobi constraints on the second-layer coefficient family. -/
def DiagonalNoncentralFourRelators {d k r : ℕ} (hk : r ≤ k)
    (c : NoncentralFourRelatorData d k) : Prop :=
  (∀ i j, c.action i j 1 = diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0

/-- Groups admitting a noncentral order-four chart with the indicated scalar rank. -/
def HasDiagonalNoncentralFourChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralFourRelatorData d k,
    DiagonalNoncentralFourRelators hk c ∧ Nonempty (NoncentralFourChart c G)

private abbrev DiagonalNoncentralFourCode {d k r : ℕ} (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
    (Idx d → Fin 2 → ZMod 2) × (Fin k → Fin 2 → ZMod 2) × (StrictLowerPair k → ZMod 2) ×
      (Fin d → Fin k → ZMod 2) × (Fin d → ZMod 2) × ZMod 2

/-- Count the binary relator arrays after fixing the scalar action. -/
theorem gWith_diagonalNoncentralFourChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalNoncentralFourChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + k.choose 2 + 2 * k + d + 1 -
        (d.choose 3 - (d - r).choose 3)) := by
  let X := {c : NoncentralFourRelatorData d k // DiagonalNoncentralFourRelators hk c}
  let e (c : X) : DiagonalNoncentralFourCode (d := d) hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.2⟩, (fun p => (c.val.coeff p).2),
      c.val.lowerSquare, c.val.lowerComm, (fun i j => c.val.action i j 0),
      c.val.baseAction, c.val.baseSquare)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.1.val) hab
    have hsnd := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.2.1) hab
    have hsq := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.2.2.1) hab
    have hcomm := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.2.2.2.1) hab
    have hfree := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.2.2.2.2.1) hab
    have hact := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.2.2.2.2.2.1) hab
    have hbase := congrArg (fun c : DiagonalNoncentralFourCode (d := d) hk => c.2.2.2.2.2.2) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := by
      funext i j l
      fin_cases l
      · exact congrFun (congrFun hfree i) j
      · exact (a.property.1 i j).trans (b.property.1 i j).symm
    cases a with
    | mk a ha' =>
      cases b with
      | mk b hb' =>
        cases a
        cases b
        simp only at hc ha hsq hcomm hact hbase
        cases hc
        cases ha
        cases hsq
        cases hcomm
        cases hact
        cases hbase
        rfl
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  have hS : S ≤ k * D := by
    have h := finrank_ker_diagonalJacobi_add_choose hd hk
    dsimp only [S, D]
    omega
  calc
    _ ≤ Nat.card X := gWith_noncentralFourChart_le (DiagonalNoncentralFourRelators hk)
    _ ≤ Nat.card (DiagonalNoncentralFourCode (d := d) hk) := Nat.card_le_card_of_injective e he
    _ = 2 ^ (k * D - S) * ((2 ^ 2) ^ D * ((2 ^ 2) ^ k *
          (2 ^ k.choose 2 * ((2 ^ k) ^ d * (2 ^ d * 2 ^ 1))))) := by
      simp only [DiagonalNoncentralFourCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, card_strictLowerPair,
        card_ker_diagonalJacobi hd hk, pow_one, D, S]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change k * D - S + (2 * D + (2 * k + (k.choose 2 + (k * d + (d + 1))))) =
        (k + 2) * D + d * k + k.choose 2 + 2 * k + d + 1 - S
      rw [Nat.add_mul k 2 D, Nat.mul_comm k d]
      omega

/-- The groups covered by charts whose normalized quotient action has rank at least three. -/
def HasHighRankNoncentralFourChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 3 ≤ r ∧ r ≤ d ∧ ∃ hk : r ≤ k, HasDiagonalNoncentralFourChart d hk G

/-- Sum over the normalized ranks and retain the Jacobi saving at rank three. -/
theorem gWith_highRankNoncentralFourChart_le (d k : ℕ) :
    gWith (HasHighRankNoncentralFourChart d k) (2 ^ ((2 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + k.choose 2 + 2 * k + d + 1 -
        (d.choose 3 - (d - 3).choose 3)) := by
  let I := {r : Fin (d + 1) // 3 ≤ r.val ∧ r.val ≤ k}
  let n := 2 ^ ((2 + k) + d)
  let Q (i : I) := HasDiagonalNoncentralFourChart d i.property.2
  let B := 2 ^ ((k + 2) * (d * (d + 1) / 2) + d * k + k.choose 2 + 2 * k + d + 1 -
    (d.choose 3 - (d - 3).choose 3))
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  calc
    _ ≤ ∑ i, gWith (Q i) n := by
      apply gWith_le_sum_of_order_cover Q
      rintro G _ ⟨r, hr, hd, hk, hchart⟩
      exact ⟨⟨⟨r, Nat.lt_succ_of_le hd⟩, hr, hk⟩, hchart⟩
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => by
      apply (gWith_diagonalNoncentralFourChart_le (Nat.le_of_lt_succ i.val.isLt) i.property.2).trans
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.sub_le_sub_left
      apply Nat.sub_le_sub_left
      exact Nat.choose_le_choose 3 (Nat.sub_le_sub_left i.property.1 d)
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_diagonalNoncentralFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalNoncentralFourChart_le

/-- info: 'Erdos1160.Higman.gWith_highRankNoncentralFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highRankNoncentralFourChart_le
