module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanJacobiProfile

import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- Fix the first scalar action to the diagonal pairing and impose its
Jacobi constraints on the binary coefficient family. -/
def DiagonalFirstScalarRelators {d k r t : ℕ} (hk : r ≤ k)
    (c : CentralThirdLayerRelatorData d k (t + 1)) : Prop :=
  (∀ i j, c.action i j 0 = diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0

/-- Groups admitting a chart with a fixed normalized first scalar action. -/
def HasDiagonalFirstScalarChart {k r : ℕ} (d t : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k (t + 1),
    DiagonalFirstScalarRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev FirstScalarChartCode {d k r : ℕ} (t : ℕ) (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
    (Idx d → Fin (t + 1) → ZMod 2) × (Fin k → Fin (t + 1) → ZMod 2) ×
      (Fin d → Fin k → Fin t → ZMod 2)

private theorem card_firstScalarChartCode {d k r t : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card (FirstScalarChartCode (d := d) t hk) =
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + t * d * k + (t + 1) * k -
        (d.choose 3 - (d - r).choose 3)) := by
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  have hS : S ≤ k * D := by
    have h := finrank_ker_diagonalJacobi_add_choose hd hk
    dsimp only [S, D]
    omega
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ (t + 1)) ^ D * ((2 ^ (t + 1)) ^ k * ((2 ^ t) ^ k) ^ d)) := by
      simp only [FirstScalarChartCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, card_ker_diagonalJacobi hd hk, D, S]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change k * D - S + ((t + 1) * D + ((t + 1) * k + t * k * d)) =
        (k + (t + 1)) * D + t * d * k + (t + 1) * k - S
      rw [Nat.add_mul k (t + 1) D, show t * k * d = t * d * k by ac_rfl]
      omega

/-- A normalized first scalar action costs no bits. Each of the remaining
`t` scalar actions contributes a free array. -/
theorem gWith_diagonalFirstScalarChart_le {d k r t : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalFirstScalarChart d t hk) (2 ^ (((t + 1) + k) + d)) ≤
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + t * d * k + (t + 1) * k -
        (d.choose 3 - (d - r).choose 3)) := by
  let X := {c : CentralThirdLayerRelatorData d k (t + 1) // DiagonalFirstScalarRelators hk c}
  let e (c : X) : FirstScalarChartCode (d := d) t hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.2⟩, (fun p => (c.val.coeff p).2),
      c.val.lowerSquare, fun i j l => c.val.action i j l.succ)
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : FirstScalarChartCode (d := d) t hk => c.1.val) hab
    have hsnd := congrArg (fun c : FirstScalarChartCode (d := d) t hk => c.2.1) hab
    have hlow := congrArg (fun c : FirstScalarChartCode (d := d) t hk => c.2.2.1) hab
    have hfree := congrArg (fun c : FirstScalarChartCode (d := d) t hk => c.2.2.2) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := by
      funext i j l
      refine Fin.cases ?_ (fun s => ?_) l
      · exact (a.property.1 i j).trans (b.property.1 i j).symm
      · exact congrFun (congrFun (congrFun hfree i) j) s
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
  calc
    _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (DiagonalFirstScalarRelators hk)
    _ ≤ Nat.card (FirstScalarChartCode (d := d) t hk) := Nat.card_le_card_of_injective e he
    _ = _ := card_firstScalarChartCode hd hk

/-- The normalized first scalar action has rank at least four. -/
def HasHighRankFirstScalarChart (d k t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 4 ≤ r ∧ r ≤ d ∧ ∃ hk : r ≤ k, HasDiagonalFirstScalarChart d t hk G

/-- The union over allowed ranks costs at most `d + 1` and retains
the Jacobi saving at rank four. -/
theorem gWith_highRankFirstScalarChart_le (d k t : ℕ) :
    gWith (HasHighRankFirstScalarChart d k t) (2 ^ (((t + 1) + k) + d)) ≤
      (d + 1) * 2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + t * d * k + (t + 1) * k -
        (d.choose 3 - (d - 4).choose 3)) := by
  let I := {r : Fin (d + 1) // 4 ≤ r.val ∧ r.val ≤ k}
  let n := 2 ^ (((t + 1) + k) + d)
  let Q (i : I) := HasDiagonalFirstScalarChart d t i.property.2
  let B := 2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + t * d * k + (t + 1) * k -
    (d.choose 3 - (d - 4).choose 3))
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  have hb (i : I) : gWith (Q i) n ≤ B := by
    apply (gWith_diagonalFirstScalarChart_le (t := t) (Nat.le_of_lt_succ i.val.isLt) i.property.2).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.sub_le_sub_left
    apply Nat.sub_le_sub_left
    exact Nat.choose_le_choose 3 (Nat.sub_le_sub_left i.property.1 d)
  calc
    _ ≤ ∑ i : I, gWith (Q i) n := by
      apply gWith_le_sum_of_order_cover Q
      rintro G _ ⟨r, hr, hd, hk, hchart⟩
      exact ⟨⟨⟨r, Nat.lt_succ_of_le hd⟩, hr, hk⟩, hchart⟩
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

abbrev DiagonalThreeScalarRelators {d k r : ℕ} (hk : r ≤ k)
    (c : CentralThirdLayerRelatorData d k 3) : Prop :=
  DiagonalFirstScalarRelators hk c

abbrev HasDiagonalThreeScalarChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  HasDiagonalFirstScalarChart d 2 hk G

theorem gWith_diagonalThreeScalarChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalThreeScalarChart d hk) (2 ^ ((3 + k) + d)) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k -
        (d.choose 3 - (d - r).choose 3)) :=
  gWith_diagonalFirstScalarChart_le (t := 2) hd hk

abbrev HasHighRankThreeScalarChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasHighRankFirstScalarChart d k 2 G

theorem gWith_highRankThreeScalarChart_le (d k : ℕ) :
    gWith (HasHighRankThreeScalarChart d k) (2 ^ ((3 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k -
        (d.choose 3 - (d - 4).choose 3)) :=
  gWith_highRankFirstScalarChart_le d k 2

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_diagonalFirstScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalFirstScalarChart_le

/-- info: 'Erdos1160.Higman.gWith_highRankFirstScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highRankFirstScalarChart_le

/-- info: 'Erdos1160.Higman.gWith_diagonalThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalThreeScalarChart_le

/-- info: 'Erdos1160.Higman.gWith_highRankThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_highRankThreeScalarChart_le
