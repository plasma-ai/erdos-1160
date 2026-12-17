module

public import Erdos1160.Definitions

import all Erdos1160.OrderOneThousandTwoHundredTwentyFour
import all Erdos1160.OrderOneThousandTwoHundredTwentyFourStabilizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The two-point stabilizer at order 1224

Multiplication by four modulo seventeen generates the marked two-point
stabilizer. It fixes the marked pair and has four cycles of length four.
Every permutation in the faithful image swapping the pair normalizes
this cyclic subgroup.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

private def order1224QuarterTurn : Perm (Fin 18) :=
  ([1, 4, 16, 13] : List (Fin 18)).formPerm * ([2, 8, 15, 9] : List (Fin 18)).formPerm *
    ([3, 12, 14, 5] : List (Fin 18)).formPerm * ([6, 7, 11, 10] : List (Fin 18)).formPerm

private theorem cycleType_formPerm_four (l : List (Fin 18)) (hl : l.Nodup) (hlen : l.length = 4) :
    l.formPerm.cycleType = {4} := by
  have hcycle := List.isCycle_formPerm hl (by omega)
  have hsupport : l.formPerm.support = l.toFinset := by
    apply List.support_formPerm_of_nodup l hl
    rintro _ rfl
    simp at hlen
  rw [hcycle.cycleType, hsupport, List.toFinset_card_of_nodup hl, hlen]

private theorem cycleType_order1224QuarterTurn :
    order1224QuarterTurn.cycleType = Multiset.replicate 4 4 := by
  let a : List (Fin 18) := [1, 4, 16, 13]
  let b : List (Fin 18) := [2, 8, 15, 9]
  let c : List (Fin 18) := [3, 12, 14, 5]
  let d : List (Fin 18) := [6, 7, 11, 10]
  have hab : Perm.Disjoint a.formPerm b.formPerm := by
    change ∀ i : Fin 18, a.formPerm i = i ∨ b.formPerm i = i
    decide +kernel
  have habc : Perm.Disjoint (a.formPerm * b.formPerm) c.formPerm := by
    change ∀ i : Fin 18, (a.formPerm * b.formPerm) i = i ∨ c.formPerm i = i
    decide +kernel
  have habcd : Perm.Disjoint (a.formPerm * b.formPerm * c.formPerm) d.formPerm := by
    change ∀ i : Fin 18, (a.formPerm * b.formPerm * c.formPerm) i = i ∨ d.formPerm i = i
    decide +kernel
  change (a.formPerm * b.formPerm * c.formPerm * d.formPerm).cycleType = Multiset.replicate 4 4
  rw [habcd.cycleType_mul, habc.cycleType_mul, hab.cycleType_mul,
    cycleType_formPerm_four a (by decide) rfl, cycleType_formPerm_four b (by decide) rfl,
    cycleType_formPerm_four c (by decide) rfl, cycleType_formPerm_four d (by decide) rfl]
  decide

private theorem orderOf_order1224QuarterTurn : orderOf order1224QuarterTurn = 4 := by
  rw [← Perm.lcm_cycleType, cycleType_order1224QuarterTurn]
  decide

private theorem order1224QuarterTurn_normalizes_prime :
    order1224QuarterTurn ∈ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) := by
  have hconj : order1224QuarterTurn * order1224Cycle * order1224QuarterTurn⁻¹ =
      order1224Cycle ^ 4 := by
    apply Equiv.ext
    decide +kernel
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rw [order1224PrimeSubgroup, MonoidHom.map_zpowers]
  change zpowers (order1224QuarterTurn * order1224Cycle * order1224QuarterTurn⁻¹) = zpowers order1224Cycle
  rw [hconj]
  apply eq_of_le_of_card_ge (zpowers_le.mpr (npow_mem_zpowers _ _))
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, orderOf_order1224Cycle]
  decide

private theorem order1224QuarterTurn_mem_stabilizer
    (hP : order1224PrimeSubgroup ≤ order1224MarkedStabilizer)
    (hSN : order1224MarkedStabilizer ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hS : Nat.card order1224MarkedStabilizer = 68) :
    order1224QuarterTurn ∈ order1224MarkedStabilizer := by
  let N := normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18)))
  let π := order1224PrimeSubgroup.normalizerMonoidHom
  let A := order1224MarkedStabilizer.subgroupOf N
  let t : N := ⟨order1224QuarterTurn, order1224QuarterTurn_normalizes_prime⟩
  have hk : π.ker = order1224PrimeSubgroup.subgroupOf N := by
    change order1224PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order1224PrimeSubgroup]
  have hAk : π.ker ≤ A := hk.symm ▸ fun _ hx => hP hx
  have hkc : Nat.card π.ker = 17 := by
    rw [hk, Nat.card_congr (subgroupOfEquivOfLe
      (le_normalizer : order1224PrimeSubgroup ≤ N)).toEquiv, card_order1224PrimeSubgroup]
  have hAc : Nat.card A = 68 := (Nat.card_congr (subgroupOfEquivOfLe hSN).toEquiv).trans hS
  have hprod := card_ker_mul_card_range (π.comp A.subtype)
  rw [MonoidHom.range_comp, range_subtype] at hprod
  change Nat.card (π.ker.subgroupOf A) * Nat.card (A.map π) = Nat.card A at hprod
  rw [Nat.card_congr (subgroupOfEquivOfLe hAk).toEquiv, hkc, hAc] at hprod
  have hcard : Nat.card (A.map π) = 4 := by omega
  have ht : t ^ 4 = 1 := by
    apply Subtype.ext
    change order1224QuarterTurn ^ 4 = 1
    rw [← orderOf_order1224QuarterTurn]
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
private noncomputable def order1224PairStabilizer : Subgroup (Perm (Fin 18)) :=
  order1224MarkedStabilizer ⊓ stabilizer (Perm (Fin 18)) (0 : Fin 18)

/-- If the marked model occurs, its two-point stabilizer has order four. -/
private theorem card_order1224PairStabilizer
    (hP : order1224PrimeSubgroup ≤ order1224MarkedStabilizer)
    (hfixed : order1224MarkedStabilizer ≤ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    (hcard : Nat.card order1224MarkedStabilizer = 68) :
    Nat.card order1224PairStabilizer = 4 := by
  classical
  let S := order1224MarkedStabilizer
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
  have hD : Nat.card D = 4 := by
    have hp := D.card_mul_index
    rw [hidx, show Nat.card S = 68 from hcard] at hp
    omega
  have hEq : D = order1224PairStabilizer.subgroupOf S := by
    ext x
    change ((x : Perm (Fin 18)) 0 = 0) ↔ (x : Perm (Fin 18)) ∈ order1224PairStabilizer
    rw [order1224PairStabilizer]
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  rw [hEq, Nat.card_congr
    (subgroupOfEquivOfLe (show order1224PairStabilizer ≤ S by unfold order1224PairStabilizer; exact inf_le_left)).toEquiv] at hD
  exact hD

/-- A permutation in the image swapping the marked pair normalizes the
two-point stabilizer. -/
private theorem order1224_swap_mem_pair_normalizer {I : Subgroup (Perm (Fin 18))}
    (hS : order1224MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    {y : Perm (Fin 18)} (hy : y ∈ I) (ha : y order1224MarkedPoint = 0)
    (h0 : y 0 = order1224MarkedPoint) :
    y ∈ normalizer (order1224PairStabilizer : Set (Perm (Fin 18))) := by
  have hconj (g : Perm (Fin 18)) (hg : g ∈ I) (hga : g order1224MarkedPoint = 0)
      (hg0 : g 0 = order1224MarkedPoint) (d : Perm (Fin 18))
      (hd : d ∈ order1224PairStabilizer) : g * d * g⁻¹ ∈ order1224PairStabilizer := by
    rw [order1224PairStabilizer, hS] at hd ⊢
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

private theorem order1224PairStabilizer_eq_zpowers
    (hP : order1224PrimeSubgroup ≤ order1224MarkedStabilizer)
    (hSN : order1224MarkedStabilizer ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hS : Nat.card order1224MarkedStabilizer = 68)
    (hfixed : order1224MarkedStabilizer ≤ stabilizer (Perm (Fin 18)) order1224MarkedPoint) :
    order1224PairStabilizer = zpowers order1224QuarterTurn := by
  symm
  refine eq_of_le_of_card_ge (zpowers_le.mpr ⟨order1224QuarterTurn_mem_stabilizer hP hSN hS, ?_⟩) ?_
  · show order1224QuarterTurn 0 = 0
    decide +kernel
  · rw [card_order1224PairStabilizer hP hfixed hS, Nat.card_zpowers, orderOf_order1224QuarterTurn]

private theorem card_normalizer_order1224QuarterTurn_le :
    Nat.card (normalizer (zpowers order1224QuarterTurn : Set (Perm (Fin 18)))) ≤ 24576 := by
  let D := zpowers order1224QuarterTurn
  let : IsCyclic D := isCyclic_zpowers _
  have hcard : Nat.card D = 4 := by rw [Nat.card_zpowers, orderOf_order1224QuarterTurn]
  have hcent : Nat.card (centralizer (D : Set (Perm (Fin 18)))) = 12288 := by
    change Nat.card (centralizer (zpowers order1224QuarterTurn : Set (Perm (Fin 18)))) = 12288
    rw [zpowers_eq_closure, centralizer_closure, Perm.nat_card_centralizer,
      cycleType_order1224QuarterTurn, Fintype.card_fin]
    decide
  let f := D.normalizerMonoidHom
  have hk : Nat.card f.ker = 12288 := by
    change Nat.card D.normalizerMonoidHom.ker = 12288
    rw [normalizerMonoidHom_ker, Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (D : Set (Perm (Fin 18))))).toEquiv, hcent]
  have haut : Nat.card (MulAut D) = 2 := by rw [IsCyclic.card_mulAut, hcard]; decide
  have hr : Nat.card f.range ≤ 2 := haut ▸ f.range.card_le_card_group
  change Nat.card (normalizer (D : Set (Perm (Fin 18)))) ≤ 24576
  rw [← card_ker_mul_card_range f, hk]
  exact Nat.mul_le_mul_left _ hr

private theorem gWith_faithful_order1224_sylow_action_sharp_le :
    gWith HasFaithfulOrder1224SylowAction 1224 ≤ 24576 := by
  classical
  let D := normalizer (zpowers order1224QuarterTurn : Set (Perm (Fin 18)))
  let model (y : D) :=
    cls (FiniteGrp.of ↥(order1224MarkedStabilizer ⊔ zpowers (y : Perm (Fin 18))))
  have hcover : classesWith HasFaithfulOrder1224SylowAction 1224 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hf⟩, rfl⟩
    obtain ⟨I, ⟨e⟩, hP, hSN, hcard, hS, htrans⟩ := exists_order1224_marked_image G hG hf
    obtain ⟨y, hy, ha, h0⟩ := exists_order1224_swap_mover hS hP htrans
    have hfixed := hS.symm ▸ (inf_le_right :
      I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint ≤ stabilizer _ order1224MarkedPoint)
    have hD := order1224PairStabilizer_eq_zpowers hP hSN hcard hfixed
    have hm : y ∈ D := by
      change y ∈ normalizer (zpowers order1224QuarterTurn : Set (Perm (Fin 18)))
      rw [← hD]
      exact order1224_swap_mem_pair_normalizer hS hy ha h0
    refine ⟨⟨y, hm⟩, (cls_eq_iff _ _).mpr ⟨?_⟩⟩
    exact (e.trans (MulEquiv.subgroupCongr (order1224_image_eq_sup_stabilizer hS hP hy ha))).symm
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card D := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := card_normalizer_order1224QuarterTurn_le

/-- There are at most 83266512 group classes at order 1224. -/
theorem g_one_thousand_two_hundred_twenty_four_sharp_le : g 1224 ≤ 83266512 := by
  let A := classesWith (HasNormalPrime 17) 1224
  let B := classesWith (HasNormalPrime 2) 1224
  let C := classesWith HasNormalOrderFour1224 1224
  let D := classesWith HasFaithfulOrder1224SylowAction 1224
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1224} ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1224_sylow_cases G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
  have hfin : (A ∪ (B ∪ (C ∪ D))).Finite := (classesWith_finite _ _).union
    ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))
  calc
    _ ≤ (A ∪ (B ∪ (C ∪ D))).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ (C ∪ D)).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + (C ∪ D).ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ A.ncard + (B.ncard + (C.ncard + D.ncard)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Set.ncard_union_le _ _) _) _
    _ ≤ _ := Nat.add_le_add order1224_normal_seventeen_count_le
      (Nat.add_le_add order1224_normal_two_count_le
        (Nat.add_le_add gWith_order1224_normal_four_le gWith_faithful_order1224_sylow_action_sharp_le))

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_two_hundred_twenty_four_sharp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_two_hundred_twenty_four_sharp_le
