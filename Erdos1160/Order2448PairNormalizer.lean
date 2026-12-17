module

public import Erdos1160.Order2448MarkedImage
import all Erdos1160.OrderOneThousandTwoHundredTwentyFourStabilizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The two-point stabilizer on eighteen letters

Multiplication by two modulo seventeen has two cycles of length eight.
It generates the two-point stabilizer in each faithful marked image.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

def order2448Multiplier : Perm (Fin 18) :=
  ([1, 2, 4, 8, 16, 15, 13, 9] : List (Fin 18)).formPerm *
    ([3, 6, 12, 7, 14, 11, 5, 10] : List (Fin 18)).formPerm

private theorem cycleType_formPerm_eight (l : List (Fin 18)) (hl : l.Nodup) (hlen : l.length = 8) :
    l.formPerm.cycleType = {8} := by
  have hcycle := List.isCycle_formPerm hl (by omega)
  have hsupport : l.formPerm.support = l.toFinset := by
    apply List.support_formPerm_of_nodup l hl
    rintro _ rfl
    simp at hlen
  rw [hcycle.cycleType, hsupport, List.toFinset_card_of_nodup hl, hlen]

private theorem cycleType_order2448Multiplier :
    order2448Multiplier.cycleType = Multiset.replicate 2 8 := by
  let a : List (Fin 18) := [1, 2, 4, 8, 16, 15, 13, 9]
  let b : List (Fin 18) := [3, 6, 12, 7, 14, 11, 5, 10]
  have hd : Perm.Disjoint a.formPerm b.formPerm := by
    change ∀ i : Fin 18, a.formPerm i = i ∨ b.formPerm i = i
    decide +kernel
  change (a.formPerm * b.formPerm).cycleType = Multiset.replicate 2 8
  rw [hd.cycleType_mul, cycleType_formPerm_eight a (by decide) rfl,
    cycleType_formPerm_eight b (by decide) rfl]
  decide

theorem orderOf_order2448Multiplier : orderOf order2448Multiplier = 8 := by
  rw [← Perm.lcm_cycleType, cycleType_order2448Multiplier]
  decide

private theorem order2448Multiplier_normalizes_prime :
    order2448Multiplier ∈ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) := by
  have hconj : order2448Multiplier * order1224Cycle * order2448Multiplier⁻¹ =
      order1224Cycle ^ 2 := by
    apply Equiv.ext
    decide +kernel
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rw [order1224PrimeSubgroup, MonoidHom.map_zpowers]
  change zpowers (order2448Multiplier * order1224Cycle * order2448Multiplier⁻¹) = zpowers order1224Cycle
  rw [hconj]
  apply eq_of_le_of_card_ge (zpowers_le.mpr (npow_mem_zpowers _ _))
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, orderOf_order1224Cycle]
  decide

private theorem order2448Multiplier_mem_stabilizer
    (hP : order1224PrimeSubgroup ≤ order2448MarkedStabilizer)
    (hSN : order2448MarkedStabilizer ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hS : Nat.card order2448MarkedStabilizer = 136) :
    order2448Multiplier ∈ order2448MarkedStabilizer := by
  let N := normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18)))
  let π := order1224PrimeSubgroup.normalizerMonoidHom
  let A := order2448MarkedStabilizer.subgroupOf N
  let t : N := ⟨order2448Multiplier, order2448Multiplier_normalizes_prime⟩
  have hk : π.ker = order1224PrimeSubgroup.subgroupOf N := by
    change order1224PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order1224PrimeSubgroup]
  have hAk : π.ker ≤ A := hk.symm ▸ fun _ hx => hP hx
  have hkc : Nat.card π.ker = 17 := by
    rw [hk, Nat.card_congr (subgroupOfEquivOfLe
      (le_normalizer : order1224PrimeSubgroup ≤ N)).toEquiv, card_order1224PrimeSubgroup]
  have hAc : Nat.card A = 136 := (Nat.card_congr (subgroupOfEquivOfLe hSN).toEquiv).trans hS
  have hprod := card_ker_mul_card_range (π.comp A.subtype)
  rw [MonoidHom.range_comp, range_subtype] at hprod
  change Nat.card (π.ker.subgroupOf A) * Nat.card (A.map π) = Nat.card A at hprod
  rw [Nat.card_congr (subgroupOfEquivOfLe hAk).toEquiv, hkc, hAc] at hprod
  have hcard : Nat.card (A.map π) = 8 := by omega
  have ht : t ^ 8 = 1 := by
    apply Subtype.ext
    change order2448Multiplier ^ 8 = 1
    rw [← orderOf_order2448Multiplier]
    exact pow_orderOf_eq_one _
  let := isCyclic_mulAut_order1224PrimeSubgroup
  have hd : Nat.card (zpowers (π t)) ∣ Nat.card (A.map π) := by
    rw [hcard, Nat.card_zpowers]
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, ht, map_one]
  have htmem : t ∈ A := by
    rw [← comap_map_eq_self hAk]
    exact IsCyclic.subgroup_le_iff_card_dvd.mpr hd (mem_zpowers _)
  exact htmem

/-- The subgroup fixing both marked points. -/
noncomputable def order2448PairStabilizer : Subgroup (Perm (Fin 18)) :=
  order2448MarkedStabilizer ⊓ stabilizer (Perm (Fin 18)) (0 : Fin 18)

/-- If the marked model occurs, its two-point stabilizer has order eight. -/
private theorem card_order2448PairStabilizer
    (hP : order1224PrimeSubgroup ≤ order2448MarkedStabilizer)
    (hfixed : order2448MarkedStabilizer ≤ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    (hcard : Nat.card order2448MarkedStabilizer = 136) :
    Nat.card order2448PairStabilizer = 8 := by
  classical
  let S := order2448MarkedStabilizer
  let D := stabilizer S (0 : Fin 18)
  have horbit : orbit S (0 : Fin 18) = (Set.univ \ {order1224MarkedPoint} : Set (Fin 18)) := by
    ext i
    have hiff : i ∈ (Set.univ \ {order1224MarkedPoint} : Set (Fin 18)) ↔
        i ≠ order1224MarkedPoint := by simp
    rw [hiff]
    constructor
    · rintro ⟨s, hs⟩ hi
      have hs' : (s : Perm (Fin 18)) 0 = order1224MarkedPoint := hs.trans hi
      have hsa : (s : Perm (Fin 18)) order1224MarkedPoint = order1224MarkedPoint := hfixed s.property
      exact (by decide : (0 : Fin 18) ≠ order1224MarkedPoint) (s.val.injective (hs'.trans hsa.symm))
    · intro hi
      obtain ⟨k, hk⟩ := isCycle_order1224Cycle.exists_pow_eq
        (mt (order1224Cycle_fixed_iff 0).mp (by decide))
        (mt (order1224Cycle_fixed_iff i).mp hi)
      exact ⟨⟨order1224Cycle ^ k, S.pow_mem (hP (mem_zpowers order1224Cycle)) k⟩, hk⟩
  have hidx : D.index = 17 := by
    change (stabilizer S (0 : Fin 18)).index = _
    rw [index_stabilizer, horbit, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ, Nat.card_fin]
  have hD : Nat.card D = 8 := by
    have hp := D.card_mul_index
    rw [hidx, show Nat.card S = 136 from hcard] at hp
    omega
  have hEq : D = order2448PairStabilizer.subgroupOf S := by
    ext x
    change ((x : Perm (Fin 18)) 0 = 0) ↔ (x : Perm (Fin 18)) ∈ order2448PairStabilizer
    rw [order2448PairStabilizer]
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  rw [hEq, Nat.card_congr
    (subgroupOfEquivOfLe (show order2448PairStabilizer ≤ S by unfold order2448PairStabilizer; exact inf_le_left)).toEquiv] at hD
  exact hD

/-- A permutation in the image swapping the marked pair normalizes the
two-point stabilizer. -/
theorem order2448_swap_mem_pair_normalizer {I : Subgroup (Perm (Fin 18))}
    (hS : order2448MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    {y : Perm (Fin 18)} (hy : y ∈ I) (ha : y order1224MarkedPoint = 0)
    (h0 : y 0 = order1224MarkedPoint) :
    y ∈ normalizer (order2448PairStabilizer : Set (Perm (Fin 18))) := by
  have hconj (g : Perm (Fin 18)) (hg : g ∈ I) (hga : g order1224MarkedPoint = 0)
      (hg0 : g 0 = order1224MarkedPoint) (d : Perm (Fin 18))
      (hd : d ∈ order2448PairStabilizer) : g * d * g⁻¹ ∈ order2448PairStabilizer := by
    rw [order2448PairStabilizer, hS] at hd ⊢
    have hia : g⁻¹ order1224MarkedPoint = 0 := g.symm_apply_eq.mpr hg0.symm
    have hi0 : g⁻¹ 0 = order1224MarkedPoint := g.symm_apply_eq.mpr hga.symm
    refine ⟨⟨I.mul_mem (I.mul_mem hg hd.1.1) (I.inv_mem hg), ?_⟩, ?_⟩
    · change (g * d * g⁻¹) order1224MarkedPoint = order1224MarkedPoint
      rw [Perm.mul_apply, Perm.mul_apply, hia, show d 0 = 0 from hd.2, hg0]
    · change (g * d * g⁻¹) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply, hi0, show d order1224MarkedPoint = _ from hd.1.2, hga]
  apply Subgroup.mem_normalizer_iff.mpr
  intro d
  refine ⟨hconj y hy ha h0 d, fun h => ?_⟩
  have hia : y⁻¹ order1224MarkedPoint = 0 := y.symm_apply_eq.mpr h0.symm
  have hi0 : y⁻¹ 0 = order1224MarkedPoint := y.symm_apply_eq.mpr ha.symm
  simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
    hconj y⁻¹ (I.inv_mem hy) hia hi0 (y * d * y⁻¹) h

theorem order2448PairStabilizer_eq_zpowers
    (hP : order1224PrimeSubgroup ≤ order2448MarkedStabilizer)
    (hSN : order2448MarkedStabilizer ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hS : Nat.card order2448MarkedStabilizer = 136)
    (hfixed : order2448MarkedStabilizer ≤ stabilizer (Perm (Fin 18)) order1224MarkedPoint) :
    order2448PairStabilizer = zpowers order2448Multiplier := by
  symm
  refine eq_of_le_of_card_ge (zpowers_le.mpr ⟨order2448Multiplier_mem_stabilizer hP hSN hS, ?_⟩) ?_
  · show order2448Multiplier 0 = 0
    decide +kernel
  · rw [card_order2448PairStabilizer hP hfixed hS, Nat.card_zpowers, orderOf_order2448Multiplier]

theorem card_normalizer_order2448Multiplier_le :
    Nat.card (normalizer (zpowers order2448Multiplier : Set (Perm (Fin 18)))) ≤ 1024 := by
  let D := zpowers order2448Multiplier
  let : IsCyclic D := isCyclic_zpowers _
  have hcard : Nat.card D = 8 := by rw [Nat.card_zpowers, orderOf_order2448Multiplier]
  have hcent : Nat.card (centralizer (D : Set (Perm (Fin 18)))) = 256 := by
    change Nat.card (centralizer (zpowers order2448Multiplier : Set (Perm (Fin 18)))) = 256
    rw [zpowers_eq_closure, centralizer_closure, Perm.nat_card_centralizer,
      cycleType_order2448Multiplier, Fintype.card_fin]
    decide
  let f := D.normalizerMonoidHom
  have hk : Nat.card f.ker = 256 := by
    change Nat.card D.normalizerMonoidHom.ker = 256
    rw [normalizerMonoidHom_ker, Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (D : Set (Perm (Fin 18))))).toEquiv, hcent]
  have haut : Nat.card (MulAut D) = 4 := by rw [IsCyclic.card_mulAut, hcard]; decide
  have hr : Nat.card f.range ≤ 4 := haut ▸ f.range.card_le_card_group
  change Nat.card (normalizer (D : Set (Perm (Fin 18)))) ≤ 1024
  rw [← card_ker_mul_card_range f, hk]
  exact Nat.mul_le_mul_left _ hr

end Erdos1160
