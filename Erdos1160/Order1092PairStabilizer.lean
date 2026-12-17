module

public import Erdos1160.Order1092MarkedImage

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# The two-point stabilizer at order 1092

The marked stabilizer has an orbit of thirteen points. Its subgroup
fixing zero has order six, and each mover swapping the marked
points normalizes this subgroup.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

/-- The subgroup fixing both marked points. -/
noncomputable def order1092PairStabilizer : Subgroup (Perm (Fin 14)) :=
  order1092MarkedStabilizer ⊓ stabilizer (Perm (Fin 14)) (0 : Fin 14)

/-- If the marked model occurs, its two-point stabilizer has order six. -/
theorem card_order1092PairStabilizer
    (hP : order1092PrimeSubgroup ≤ order1092MarkedStabilizer)
    (hfixed : order1092MarkedStabilizer ≤ stabilizer (Perm (Fin 14)) order1092MarkedPoint)
    (hcard : Nat.card order1092MarkedStabilizer = 78) :
    Nat.card order1092PairStabilizer = 6 := by
  classical
  let S := order1092MarkedStabilizer
  let D := stabilizer S (0 : Fin 14)
  have horbit : orbit S (0 : Fin 14) = (Set.univ \ {order1092MarkedPoint} : Set (Fin 14)) := by
    ext i
    have hiff : i ∈ (Set.univ \ {order1092MarkedPoint} : Set (Fin 14)) ↔
        i ≠ order1092MarkedPoint := by simp
    rw [hiff]
    constructor
    · rintro ⟨s, hs⟩ hi
      have hs' : (s : Perm (Fin 14)) 0 = order1092MarkedPoint := hs.trans hi
      have hsa : (s : Perm (Fin 14)) order1092MarkedPoint = order1092MarkedPoint := hfixed s.property
      exact (by decide : (0 : Fin 14) ≠ order1092MarkedPoint) (s.val.injective (hs'.trans hsa.symm))
    · intro hi
      obtain ⟨k, hk⟩ := isCycle_order1092Cycle.exists_pow_eq
        (mt (order1092Cycle_fixed_iff 0).mp (by decide))
        (mt (order1092Cycle_fixed_iff i).mp hi)
      exact ⟨⟨order1092Cycle ^ k, S.pow_mem (hP (mem_zpowers order1092Cycle)) k⟩, hk⟩
  have hidx : D.index = 13 := by
    change (stabilizer S (0 : Fin 14)).index = _
    rw [index_stabilizer, horbit, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ, Nat.card_fin]
  have hD : Nat.card D = 6 := by
    have hp := D.card_mul_index
    rw [hidx, show Nat.card S = 78 from hcard] at hp
    omega
  have hEq : D = order1092PairStabilizer.subgroupOf S := by
    ext x
    change ((x : Perm (Fin 14)) 0 = 0) ↔ (x : Perm (Fin 14)) ∈ order1092PairStabilizer
    rw [order1092PairStabilizer]
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  rw [hEq, Nat.card_congr
    (subgroupOfEquivOfLe (show order1092PairStabilizer ≤ S by unfold order1092PairStabilizer; exact inf_le_left)).toEquiv] at hD
  exact hD

/-- A permutation in the image swapping the marked pair normalizes the
two-point stabilizer. -/
theorem order1092_swap_mem_pair_normalizer {I : Subgroup (Perm (Fin 14))}
    (hS : order1092MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 14)) order1092MarkedPoint)
    {y : Perm (Fin 14)} (hy : y ∈ I) (ha : y order1092MarkedPoint = 0)
    (h0 : y 0 = order1092MarkedPoint) :
    y ∈ normalizer (order1092PairStabilizer : Set (Perm (Fin 14))) := by
  have hconj (g : Perm (Fin 14)) (hg : g ∈ I) (hga : g order1092MarkedPoint = 0)
      (hg0 : g 0 = order1092MarkedPoint) (d : Perm (Fin 14))
      (hd : d ∈ order1092PairStabilizer) : g * d * g⁻¹ ∈ order1092PairStabilizer := by
    rw [order1092PairStabilizer, hS] at hd ⊢
    have hia : g⁻¹ order1092MarkedPoint = 0 := g.symm_apply_eq.mpr hg0.symm
    have hi0 : g⁻¹ 0 = order1092MarkedPoint := g.symm_apply_eq.mpr hga.symm
    refine ⟨⟨I.mul_mem (I.mul_mem hg hd.1.1) (I.inv_mem hg), ?_⟩, ?_⟩
    · change (g * d * g⁻¹) order1092MarkedPoint = order1092MarkedPoint
      rw [Perm.mul_apply, Perm.mul_apply, hia, show d 0 = 0 from hd.2, hg0]
    · change (g * d * g⁻¹) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply, hi0, show d order1092MarkedPoint = _ from hd.1.2, hga]
  apply Subgroup.mem_normalizer_iff.mpr
  intro d
  refine ⟨hconj y hy ha h0 d, fun h => ?_⟩
  have hia : y⁻¹ order1092MarkedPoint = 0 := y.symm_apply_eq.mpr h0.symm
  have hi0 : y⁻¹ 0 = order1092MarkedPoint := y.symm_apply_eq.mpr ha.symm
  simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
    hconj y⁻¹ (I.inv_mem hy) hia hi0 (y * d * y⁻¹) h

/-- The two-point stabilizer acts faithfully on the marked cyclic subgroup. -/
theorem isCyclic_order1092PairStabilizer
    (hSN : order1092MarkedStabilizer ≤
      normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))))
    (hD : Nat.card order1092PairStabilizer = 6) :
    IsCyclic order1092PairStabilizer := by
  let C := order1092PrimeSubgroup
  let D := order1092PairStabilizer
  have hDS : D ≤ order1092MarkedStabilizer := by
    change order1092MarkedStabilizer ⊓ stabilizer (Perm (Fin 14)) (0 : Fin 14) ≤ _
    exact inf_le_left
  let i : D →* normalizer (C : Set (Perm (Fin 14))) := Subgroup.inclusion (hDS.trans hSN)
  let f := C.normalizerMonoidHom.comp i
  have hdisj : Disjoint D C := Subgroup.disjoint_of_coprime_natCard (by
    change Nat.Coprime (Nat.card order1092PairStabilizer) (Nat.card order1092PrimeSubgroup)
    rw [hD, card_order1092PrimeSubgroup]
    decide)
  have hker : f.ker = ⊥ := by
    apply bot_unique
    intro x hx
    have hxC : (x : Perm (Fin 14)) ∈ C := by
      have hx' : i x ∈ C.normalizerMonoidHom.ker := hx
      rw [Subgroup.normalizerMonoidHom_ker, show
        centralizer (C : Set (Perm (Fin 14))) = C from centralizer_order1092PrimeSubgroup] at hx'
      exact hx'
    have hx' : (x : Perm (Fin 14)) ∈ D ⊓ C := ⟨x.property, hxC⟩
    rw [disjoint_iff.mp hdisj, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')
  let : IsCyclic (MulAut C) := isCyclic_mulAut_order1092PrimeSubgroup
  exact isCyclic_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hker)

end Erdos1160

/-- info: 'Erdos1160.card_order1092PairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order1092PairStabilizer

/-- info: 'Erdos1160.order1092_swap_mem_pair_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1092_swap_mem_pair_normalizer

/-- info: 'Erdos1160.isCyclic_order1092PairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isCyclic_order1092PairStabilizer
