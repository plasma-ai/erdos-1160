module

public import Erdos1160.Order2976MarkedImage

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# The two-point stabilizer at order 2976

The marked stabilizer has an orbit of 31 points. Its subgroup
fixing zero has order three, and each mover swapping the marked
points normalizes this subgroup.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

/-- The subgroup fixing both marked points. -/
noncomputable def order2976PairStabilizer : Subgroup (Perm (Fin 32)) :=
  order2976MarkedStabilizer ⊓ stabilizer (Perm (Fin 32)) (0 : Fin 32)

/-- If the marked model occurs, its two-point stabilizer has order three. -/
theorem card_order2976PairStabilizer
    (hP : order2976PrimeSubgroup ≤ order2976MarkedStabilizer)
    (hfixed : order2976MarkedStabilizer ≤ stabilizer (Perm (Fin 32)) order2976MarkedPoint)
    (hcard : Nat.card order2976MarkedStabilizer = 93) :
    Nat.card order2976PairStabilizer = 3 := by
  classical
  let S := order2976MarkedStabilizer
  let D := stabilizer S (0 : Fin 32)
  have horbit : orbit S (0 : Fin 32) = (Set.univ \ {order2976MarkedPoint} : Set (Fin 32)) := by
    ext i
    have hiff : i ∈ (Set.univ \ {order2976MarkedPoint} : Set (Fin 32)) ↔
        i ≠ order2976MarkedPoint := by simp
    rw [hiff]
    constructor
    · rintro ⟨s, hs⟩ hi
      have hs' : (s : Perm (Fin 32)) 0 = order2976MarkedPoint := hs.trans hi
      have hsa : (s : Perm (Fin 32)) order2976MarkedPoint = order2976MarkedPoint := hfixed s.property
      exact (by decide : (0 : Fin 32) ≠ order2976MarkedPoint) (s.val.injective (hs'.trans hsa.symm))
    · intro hi
      obtain ⟨k, hk⟩ := isCycle_order2976Cycle.exists_pow_eq
        (mt (order2976Cycle_fixed_iff 0).mp (by decide))
        (mt (order2976Cycle_fixed_iff i).mp hi)
      exact ⟨⟨order2976Cycle ^ k, S.pow_mem (hP (mem_zpowers order2976Cycle)) k⟩, hk⟩
  have hidx : D.index = 31 := by
    change (stabilizer S (0 : Fin 32)).index = _
    rw [index_stabilizer, horbit, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ, Nat.card_fin]
  have hD : Nat.card D = 3 := by
    have hp := D.card_mul_index
    rw [hidx, show Nat.card S = 93 from hcard] at hp
    omega
  have hEq : D = order2976PairStabilizer.subgroupOf S := by
    ext x
    change ((x : Perm (Fin 32)) 0 = 0) ↔ (x : Perm (Fin 32)) ∈ order2976PairStabilizer
    rw [order2976PairStabilizer]
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  rw [hEq, Nat.card_congr
    (subgroupOfEquivOfLe (show order2976PairStabilizer ≤ S by unfold order2976PairStabilizer; exact inf_le_left)).toEquiv] at hD
  exact hD

/-- A permutation in the image swapping the marked pair normalizes the
two-point stabilizer. -/
theorem order2976_swap_mem_pair_normalizer {I : Subgroup (Perm (Fin 32))}
    (hS : order2976MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 32)) order2976MarkedPoint)
    {y : Perm (Fin 32)} (hy : y ∈ I) (ha : y order2976MarkedPoint = 0)
    (h0 : y 0 = order2976MarkedPoint) :
    y ∈ normalizer (order2976PairStabilizer : Set (Perm (Fin 32))) := by
  have hconj (g : Perm (Fin 32)) (hg : g ∈ I) (hga : g order2976MarkedPoint = 0)
      (hg0 : g 0 = order2976MarkedPoint) (d : Perm (Fin 32))
      (hd : d ∈ order2976PairStabilizer) : g * d * g⁻¹ ∈ order2976PairStabilizer := by
    rw [order2976PairStabilizer, hS] at hd ⊢
    have hia : g⁻¹ order2976MarkedPoint = 0 := g.symm_apply_eq.mpr hg0.symm
    have hi0 : g⁻¹ 0 = order2976MarkedPoint := g.symm_apply_eq.mpr hga.symm
    refine ⟨⟨I.mul_mem (I.mul_mem hg hd.1.1) (I.inv_mem hg), ?_⟩, ?_⟩
    · change (g * d * g⁻¹) order2976MarkedPoint = order2976MarkedPoint
      rw [Perm.mul_apply, Perm.mul_apply, hia, show d 0 = 0 from hd.2, hg0]
    · change (g * d * g⁻¹) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply, hi0, show d order2976MarkedPoint = _ from hd.1.2, hga]
  apply Subgroup.mem_normalizer_iff.mpr
  intro d
  refine ⟨hconj y hy ha h0 d, fun h => ?_⟩
  have hia : y⁻¹ order2976MarkedPoint = 0 := y.symm_apply_eq.mpr h0.symm
  have hi0 : y⁻¹ 0 = order2976MarkedPoint := y.symm_apply_eq.mpr ha.symm
  simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
    hconj y⁻¹ (I.inv_mem hy) hia hi0 (y * d * y⁻¹) h

end Erdos1160
