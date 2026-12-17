module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount

import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Both scalar actions are supported on the first row, with independent
pivot coordinates. Each corresponding Jacobi constraint omits the pivot bit
on strict coefficient pairs in the common hyperplane. -/
def AlignedFourRelators {d k : ℕ} (hk : 2 ≤ k) (c : CentralThirdLayerRelatorData d k 2) : Prop :=
  (∀ i j s, c.action i j s = if i.val = 0 ∧ j.val = s.val then 1 else 0) ∧
    (∀ (p : RankOneHPair d) (s : Fin 2), (c.coeff p.val).1 ⟨s.val, s.isLt.trans_le hk⟩ = 0)

/-- Groups admitting a chart with the two aligned scalar actions. -/
def HasAlignedFourChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 2,
    AlignedFourRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev AlignedOmitted {d k : ℕ} (u : Idx d × Fin k) : Prop :=
  (u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ u.2.val < 2

private abbrev AlignedFourCode (d k : ℕ) :=
  ({u : Idx d × Fin k // ¬ AlignedOmitted u} → ZMod 2) ×
    (Idx d → Fin 2 → ZMod 2) × (Fin k → Fin 2 → ZMod 2)

private theorem card_alignedOmitted {d k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {u : Idx d × Fin k // AlignedOmitted u} = 2 * (d - 1).choose 2 := by
  let e : {u : Idx d × Fin k // AlignedOmitted u} ≃ RankOneHPair d × Fin 2 :=
    { toFun := fun u => (⟨u.val.1, u.property.1⟩, ⟨u.val.2.val, u.property.2⟩)
      invFun := fun u => ⟨(u.1.val, ⟨u.2.val, u.2.isLt.trans_le hk⟩), u.1.property, u.2.isLt⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl (Fin.ext rfl))
      right_inv := fun u => Prod.ext (Subtype.ext rfl) (Fin.ext rfl) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_rankOneHPair, Nat.mul_comm]

private theorem sq_sub_two_le_alignedSaving (d : ℕ) (hd : 2 ≤ d) :
    (d - 2) ^ 2 ≤ 2 * (d - 1).choose 2 := by
  have hmul : 2 * (d - 1).choose 2 = (d - 2) * (d - 1) := by
    rw [Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega, Nat.mul_comm (d - 1) (d - 2)]
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (d - 2)
    rw [show d - 2 + 1 = d - 1 by omega] at hq
    omega
  rw [hmul, pow_two]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem card_alignedFourCode_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card (AlignedFourCode d k) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  let D := d * (d + 1) / 2
  let S := 2 * (d - 1).choose 2
  let X := {u : Idx d × Fin k // AlignedOmitted u}
  let Y := {u : Idx d × Fin k // ¬ AlignedOmitted u}
  have hY : Fintype.card Y = k * D - S := by
    rw [show Fintype.card Y = Fintype.card (Idx d × Fin k) - Fintype.card X from
      Fintype.card_subtype_compl AlignedOmitted, card_alignedOmitted hk,
      Fintype.card_prod, Fintype.card_fin, card_idx, Nat.mul_comm D k]
  have hS : S ≤ k * D := by
    have h := Fintype.card_le_of_injective (fun p : X => p.val) Subtype.val_injective
    simpa only [X, card_alignedOmitted hk, Fintype.card_prod, Fintype.card_fin,
      card_idx, D, S, Nat.mul_comm D k] using h
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ 2) ^ D * (2 ^ 2) ^ k) := by
      simp only [AlignedFourCode, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
        Nat.card_eq_fintype_card (α := Idx d), card_idx]
      change 2 ^ Nat.card Y * ((2 ^ 2) ^ D * (2 ^ 2) ^ k) = _
      rw [Nat.card_eq_fintype_card, hY]
    _ = 2 ^ ((k + 2) * D + 2 * k - S) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      rw [Nat.add_mul]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left
      (sq_sub_two_le_alignedSaving d hd) _)

/-- The two fixed scalar actions impose a quadratic saving with no action terms. -/
theorem gWith_alignedFourChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasAlignedFourChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  let X := {c : CentralThirdLayerRelatorData d k 2 // AlignedFourRelators hk c}
  let e (c : X) : AlignedFourCode d k :=
    (fun u => (c.val.coeff u.val.1).1 u.val.2, (fun p => (c.val.coeff p).2), c.val.lowerSquare)
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      apply Prod.ext
      · funext j
        by_cases hp : AlignedOmitted (p, j)
        · let s : Fin 2 := ⟨j.val, hp.2⟩
          exact (a.property.2 ⟨p, hp.1⟩ s).trans (b.property.2 ⟨p, hp.1⟩ s).symm
        · exact congrArg (fun t : AlignedFourCode d k => t.1 ⟨(p, j), hp⟩) h
      · exact congrArg (fun t : AlignedFourCode d k => t.2.1 p) h
    have hlow := congrArg (fun t : AlignedFourCode d k => t.2.2) h
    have ha : a.val.action = b.val.action := by
      funext i j s
      exact (a.property.1 i j s).trans (b.property.1 i j s).symm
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
  exact (gWith_centralThirdLayerChart_le (AlignedFourRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_alignedFourCode_le hd hk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_alignedFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_alignedFourChart_le
