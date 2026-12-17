module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount
public import Erdos1160.HigmanBinaryRankBoundedArrays

import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Two coefficient coordinates vanish on the strict pairs of one hyperplane,
and each scalar action has rank at most one. -/
def RankOneThreeScalarRelators {d k : ℕ} (hk : 2 ≤ k)
    (c : CentralThirdLayerRelatorData d k 3) : Prop :=
  (∀ (p : RankOneHPair d) (s : Fin 2), (c.coeff p.val).1 ⟨s.val, s.isLt.trans_le hk⟩ = 0) ∧
    ∀ s : Fin 3, HasBinaryArrayRankAtMost 1 (fun i j => c.action i j s)

/-- Groups admitting a three-scalar chart with these rank-one action bounds. -/
def HasRankOneThreeScalarChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 3,
    RankOneThreeScalarRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev RankOneThreeScalarOmitted {d k : ℕ} (u : Idx d × Fin k) : Prop :=
  (u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ u.2.val < 2

private theorem card_rankOneThreeScalarOmitted {d k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {u : Idx d × Fin k // RankOneThreeScalarOmitted u} = 2 * (d - 1).choose 2 := by
  let e : {u : Idx d × Fin k // RankOneThreeScalarOmitted u} ≃ RankOneHPair d × Fin 2 :=
    { toFun := fun u => (⟨u.val.1, u.property.1⟩, ⟨u.val.2.val, u.property.2⟩)
      invFun := fun u => ⟨(u.1.val, ⟨u.2.val, u.2.isLt.trans_le hk⟩), u.1.property, u.2.isLt⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl (Fin.ext rfl))
      right_inv := fun u => Prod.ext (Subtype.ext rfl) (Fin.ext rfl) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_rankOneHPair, Nat.mul_comm]

private theorem sq_sub_two_le_rankOneThreeScalarSaving (d : ℕ) (hd : 2 ≤ d) :
    (d - 2) ^ 2 ≤ 2 * (d - 1).choose 2 := by
  have hmul : 2 * (d - 1).choose 2 = (d - 2) * (d - 1) := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega, Nat.mul_comm (d - 1) (d - 2)]
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (d - 2)
    rw [show d - 2 + 1 = d - 1 by omega] at hq
    omega
  rw [hmul, pow_two]
  exact Nat.mul_le_mul_left _ (by omega)

private abbrev RankOneBinaryArray (d k : ℕ) :=
  {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost 1 A}

private abbrev RankOneThreeScalarCode (d k : ℕ) :=
  ({u : Idx d × Fin k // ¬ RankOneThreeScalarOmitted u} → ZMod 2) ×
    (Idx d → Fin 3 → ZMod 2) × (Fin k → Fin 3 → ZMod 2) ×
      (Fin 3 → RankOneBinaryArray d k)

private theorem card_rankOneThreeScalarCode_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card (RankOneThreeScalarCode d k) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 3 * (d + k) - (d - 2) ^ 2) := by
  let D := d * (d + 1) / 2
  let S := 2 * (d - 1).choose 2
  let X := {u : Idx d × Fin k // RankOneThreeScalarOmitted u}
  let Y := {u : Idx d × Fin k // ¬ RankOneThreeScalarOmitted u}
  let A := Nat.card (RankOneBinaryArray d k)
  have hY : Fintype.card Y = k * D - S := by
    rw [show Fintype.card Y = Fintype.card (Idx d × Fin k) - Fintype.card X from
      Fintype.card_subtype_compl RankOneThreeScalarOmitted, card_rankOneThreeScalarOmitted hk,
      Fintype.card_prod, Fintype.card_fin, card_idx, Nat.mul_comm D k]
  have hS : S ≤ k * D := by
    have h := Fintype.card_le_of_injective (fun p : X => p.val) Subtype.val_injective
    simpa only [X, card_rankOneThreeScalarOmitted hk, Fintype.card_prod, Fintype.card_fin,
      card_idx, D, S, Nat.mul_comm D k] using h
  have hA : A ≤ 2 ^ (d + k) := by
    simpa only [Nat.one_mul] using card_binaryRankBoundedArray_le 1 d k
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ 3) ^ D * ((2 ^ 3) ^ k * A ^ 3)) := by
      simp only [RankOneThreeScalarCode, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
        Nat.card_eq_fintype_card (α := Idx d), card_idx]
      change 2 ^ Nat.card Y * ((2 ^ 3) ^ D * ((2 ^ 3) ^ k * A ^ 3)) = _
      rw [Nat.card_eq_fintype_card, hY]
    _ ≤ 2 ^ (k * D - S) * ((2 ^ 3) ^ D * ((2 ^ 3) ^ k * (2 ^ (d + k)) ^ 3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hA 3)))
    _ = 2 ^ ((k + 3) * D + 3 * k + 3 * (d + k) - S) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      rw [Nat.add_mul k 3 D]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left
      (sq_sub_two_le_rankOneThreeScalarSaving d hd) _)

/-- The common hyperplane gives the quadratic saving. Each of the three
scalar action arrays costs only the factors of a rank-one array. -/
theorem gWith_rankOneThreeScalarChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasRankOneThreeScalarChart d hk) (2 ^ ((3 + k) + d)) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 3 * (d + k) - (d - 2) ^ 2) := by
  let X := {c : CentralThirdLayerRelatorData d k 3 // RankOneThreeScalarRelators hk c}
  let e (c : X) : RankOneThreeScalarCode d k :=
    (fun u => (c.val.coeff u.val.1).1 u.val.2, (fun p => (c.val.coeff p).2), c.val.lowerSquare,
      fun s => ⟨fun i j => c.val.action i j s, c.property.2 s⟩)
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      apply Prod.ext
      · funext j
        by_cases hp : RankOneThreeScalarOmitted (p, j)
        · let s : Fin 2 := ⟨j.val, hp.2⟩
          exact (a.property.1 ⟨p, hp.1⟩ s).trans (b.property.1 ⟨p, hp.1⟩ s).symm
        · exact congrArg (fun t : RankOneThreeScalarCode d k => t.1 ⟨(p, j), hp⟩) h
      · exact congrArg (fun t : RankOneThreeScalarCode d k => t.2.1 p) h
    have hlow := congrArg (fun t : RankOneThreeScalarCode d k => t.2.2.1) h
    have ha : a.val.action = b.val.action := by
      funext i j s
      exact congrArg (fun t : RankOneThreeScalarCode d k => (t.2.2.2 s).val i j) h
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
  exact (gWith_centralThirdLayerChart_le (RankOneThreeScalarRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_rankOneThreeScalarCode_le hd hk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThreeScalarChart_le
