module

public import Erdos1160.Order660MarkedImage

/-!
# The two-point stabilizer at order 660

The marked stabilizer has an orbit of eleven points. Its subgroup
fixing zero has order five, and each mover swapping the marked
points normalizes this subgroup.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

/-- The subgroup fixing both marked points. -/
noncomputable def order660PairStabilizer : Subgroup (Perm (Fin 12)) :=
  order660MarkedStabilizer ⊓ stabilizer (Perm (Fin 12)) (0 : Fin 12)

/-- If the marked model occurs, its two-point stabilizer has order five. -/
theorem card_order660PairStabilizer
    (hP : order660PrimeSubgroup ≤ order660MarkedStabilizer)
    (hfixed : order660MarkedStabilizer ≤ stabilizer (Perm (Fin 12)) order660MarkedPoint)
    (hcard : Nat.card order660MarkedStabilizer = 55) :
    Nat.card order660PairStabilizer = 5 := by
  classical
  let S := order660MarkedStabilizer
  let D := stabilizer S (0 : Fin 12)
  have horbit : orbit S (0 : Fin 12) = (Set.univ \ {order660MarkedPoint} : Set (Fin 12)) := by
    ext i
    have hiff : i ∈ (Set.univ \ {order660MarkedPoint} : Set (Fin 12)) ↔
        i ≠ order660MarkedPoint := by simp
    rw [hiff]
    constructor
    · rintro ⟨s, hs⟩ hi
      have hs' : (s : Perm (Fin 12)) 0 = order660MarkedPoint := hs.trans hi
      have hsa : (s : Perm (Fin 12)) order660MarkedPoint = order660MarkedPoint := hfixed s.property
      exact (by decide : (0 : Fin 12) ≠ order660MarkedPoint) (s.val.injective (hs'.trans hsa.symm))
    · intro hi
      obtain ⟨k, hk⟩ := isCycle_order660Cycle.exists_pow_eq
        (mt (order660Cycle_fixed_iff 0).mp (by decide))
        (mt (order660Cycle_fixed_iff i).mp hi)
      exact ⟨⟨order660Cycle ^ k, S.pow_mem (hP (mem_zpowers order660Cycle)) k⟩, hk⟩
  have hidx : D.index = 11 := by
    change (stabilizer S (0 : Fin 12)).index = _
    rw [index_stabilizer, horbit, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ, Nat.card_fin]
  have hD : Nat.card D = 5 := by
    have hp := D.card_mul_index
    rw [hidx, show Nat.card S = 55 from hcard] at hp
    omega
  have hEq : D = order660PairStabilizer.subgroupOf S := by
    ext x
    change ((x : Perm (Fin 12)) 0 = 0) ↔ (x : Perm (Fin 12)) ∈ order660PairStabilizer
    rw [order660PairStabilizer]
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  rw [hEq, Nat.card_congr
    (subgroupOfEquivOfLe (show order660PairStabilizer ≤ S by unfold order660PairStabilizer; exact inf_le_left)).toEquiv] at hD
  exact hD

/-- A permutation in the image swapping the marked pair normalizes the
two-point stabilizer. -/
theorem order660_swap_mem_pair_normalizer {I : Subgroup (Perm (Fin 12))}
    (hS : order660MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 12)) order660MarkedPoint)
    {y : Perm (Fin 12)} (hy : y ∈ I) (ha : y order660MarkedPoint = 0)
    (h0 : y 0 = order660MarkedPoint) :
    y ∈ normalizer (order660PairStabilizer : Set (Perm (Fin 12))) := by
  have hconj (g : Perm (Fin 12)) (hg : g ∈ I) (hga : g order660MarkedPoint = 0)
      (hg0 : g 0 = order660MarkedPoint) (d : Perm (Fin 12))
      (hd : d ∈ order660PairStabilizer) : g * d * g⁻¹ ∈ order660PairStabilizer := by
    rw [order660PairStabilizer, hS] at hd ⊢
    have hia : g⁻¹ order660MarkedPoint = 0 := g.symm_apply_eq.mpr hg0.symm
    have hi0 : g⁻¹ 0 = order660MarkedPoint := g.symm_apply_eq.mpr hga.symm
    refine ⟨⟨I.mul_mem (I.mul_mem hg hd.1.1) (I.inv_mem hg), ?_⟩, ?_⟩
    · change (g * d * g⁻¹) order660MarkedPoint = order660MarkedPoint
      rw [Perm.mul_apply, Perm.mul_apply, hia, show d 0 = 0 from hd.2, hg0]
    · change (g * d * g⁻¹) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply, hi0, show d order660MarkedPoint = _ from hd.1.2, hga]
  apply Subgroup.mem_normalizer_iff.mpr
  intro d
  refine ⟨hconj y hy ha h0 d, fun h => ?_⟩
  have hia : y⁻¹ order660MarkedPoint = 0 := y.symm_apply_eq.mpr h0.symm
  have hi0 : y⁻¹ 0 = order660MarkedPoint := y.symm_apply_eq.mpr ha.symm
  simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
    hconj y⁻¹ (I.inv_mem hy) hia hi0 (y * d * y⁻¹) h

end Erdos1160

/-- info: 'Erdos1160.card_order660PairStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order660PairStabilizer

/-- info: 'Erdos1160.order660_swap_mem_pair_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order660_swap_mem_pair_normalizer
