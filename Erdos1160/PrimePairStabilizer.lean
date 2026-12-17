module

public import Erdos1160.PrimePairImage

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Cyclicity and order of the two-point stabilizer -/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.SeedFifteen.PrimePairRow

variable (r : PrimePairRow)

/-- The subgroup fixing both marked points. -/
noncomputable def pairStabilizer : Subgroup (Perm r.Points) :=
  r.markedStabilizer ⊓ stabilizer (Perm r.Points) (0 : r.Points)

/-- If the marked model occurs, its two-point stabilizer has the prescribed order. -/
theorem card_pairStabilizer
    (hP : r.primeGroup ≤ r.markedStabilizer)
    (hfixed : r.markedStabilizer ≤ stabilizer (Perm r.Points) r.markedPoint)
    (hcard : Nat.card r.markedStabilizer = r.stabilizerOrder) :
    Nat.card r.pairStabilizer = r.h := by
  classical
  let S := r.markedStabilizer
  let D := stabilizer S (0 : r.Points)
  have horbit : orbit S (0 : r.Points) = (Set.univ \ {r.markedPoint} : Set r.Points) := by
    ext i
    have hiff : i ∈ (Set.univ \ {r.markedPoint} : Set r.Points) ↔
        i ≠ r.markedPoint := by simp
    rw [hiff]
    constructor
    · rintro ⟨s, hs⟩ hi
      have hs' : (s : Perm r.Points) 0 = r.markedPoint := hs.trans hi
      have hsa : (s : Perm r.Points) r.markedPoint = r.markedPoint := hfixed s.property
      exact (by cases r <;> decide : (0 : r.Points) ≠ r.markedPoint) (s.val.injective (hs'.trans hsa.symm))
    · intro hi
      obtain ⟨k, hk⟩ := r.isCycle_primeCycle.exists_pow_eq
        (mt (r.primeCycle_fixed_iff 0).mp (by cases r <;> decide))
        (mt (r.primeCycle_fixed_iff i).mp hi)
      exact ⟨⟨r.primeCycle ^ k, S.pow_mem (hP (mem_zpowers r.primeCycle)) k⟩, hk⟩
  have hidx : D.index = r.p := by
    change (stabilizer S (0 : r.Points)).index = _
    rw [index_stabilizer, horbit, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ, Nat.card_fin]
    omega
  have hD : Nat.card D = r.h := by
    have hp := D.card_mul_index
    rw [hidx, show Nat.card S = r.stabilizerOrder from hcard] at hp
    exact Nat.eq_of_mul_eq_mul_right r.prime.pos (hp.trans (Nat.mul_comm _ _))
  have hEq : D = r.pairStabilizer.subgroupOf S := by
    ext x
    change ((x : Perm r.Points) 0 = 0) ↔ (x : Perm r.Points) ∈ r.pairStabilizer
    rw [pairStabilizer]
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  rw [hEq, Nat.card_congr
    (subgroupOfEquivOfLe (show r.pairStabilizer ≤ S by unfold pairStabilizer; exact inf_le_left)).toEquiv] at hD
  exact hD

/-- A permutation in the image swapping the marked pair normalizes the
two-point stabilizer. -/
theorem swap_mem_pair_normalizer {I : Subgroup (Perm r.Points)}
    (hS : r.markedStabilizer = I ⊓ stabilizer (Perm r.Points) r.markedPoint)
    {y : Perm r.Points} (hy : y ∈ I) (ha : y r.markedPoint = 0)
    (h0 : y 0 = r.markedPoint) :
    y ∈ normalizer (r.pairStabilizer : Set (Perm r.Points)) := by
  have hconj (g : Perm r.Points) (hg : g ∈ I) (hga : g r.markedPoint = 0)
      (hg0 : g 0 = r.markedPoint) (d : Perm r.Points)
      (hd : d ∈ r.pairStabilizer) : g * d * g⁻¹ ∈ r.pairStabilizer := by
    rw [pairStabilizer, hS] at hd ⊢
    have hia : g⁻¹ r.markedPoint = 0 := g.symm_apply_eq.mpr hg0.symm
    have hi0 : g⁻¹ 0 = r.markedPoint := g.symm_apply_eq.mpr hga.symm
    refine ⟨⟨I.mul_mem (I.mul_mem hg hd.1.1) (I.inv_mem hg), ?_⟩, ?_⟩
    · change (g * d * g⁻¹) r.markedPoint = r.markedPoint
      rw [Perm.mul_apply, Perm.mul_apply, hia, show d 0 = 0 from hd.2, hg0]
    · change (g * d * g⁻¹) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply, hi0, show d r.markedPoint = _ from hd.1.2, hga]
  apply Subgroup.mem_normalizer_iff.mpr
  intro d
  refine ⟨hconj y hy ha h0 d, fun h => ?_⟩
  have hia : y⁻¹ r.markedPoint = 0 := y.symm_apply_eq.mpr h0.symm
  have hi0 : y⁻¹ 0 = r.markedPoint := y.symm_apply_eq.mpr ha.symm
  simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
    hconj y⁻¹ (I.inv_mem hy) hia hi0 (y * d * y⁻¹) h

/-- The two-point stabilizer acts faithfully on the marked cyclic subgroup. -/
theorem isCyclic_pairStabilizer
    (hSN : r.markedStabilizer ≤
      normalizer (r.primeGroup : Set (Perm r.Points)))
    (hD : Nat.card r.pairStabilizer = r.h) :
    IsCyclic r.pairStabilizer := by
  let C := r.primeGroup
  let D := r.pairStabilizer
  have hDS : D ≤ r.markedStabilizer := by
    change r.markedStabilizer ⊓ stabilizer (Perm r.Points) (0 : r.Points) ≤ _
    exact inf_le_left
  let i : D →* normalizer (C : Set (Perm r.Points)) := Subgroup.inclusion (hDS.trans hSN)
  let f := C.normalizerMonoidHom.comp i
  have hdisj : Disjoint D C := Subgroup.disjoint_of_coprime_natCard (by
    change Nat.Coprime (Nat.card r.pairStabilizer) (Nat.card r.primeGroup)
    rw [hD, r.card_primeGroup]
    cases r <;> decide)
  have hker : f.ker = ⊥ := by
    apply bot_unique
    intro x hx
    have hxC : (x : Perm r.Points) ∈ C := by
      have hx' : i x ∈ C.normalizerMonoidHom.ker := hx
      rw [Subgroup.normalizerMonoidHom_ker, show
        centralizer (C : Set (Perm r.Points)) = C from r.centralizer_primeGroup] at hx'
      exact hx'
    have hx' : (x : Perm r.Points) ∈ D ⊓ C := ⟨x.property, hxC⟩
    rw [disjoint_iff.mp hdisj, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')
  let : IsCyclic (MulAut C) := r.isCyclic_mulAut_primeGroup
  exact isCyclic_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hker)

end Erdos1160.SeedFifteen.PrimePairRow
