module

public import Erdos1160.Order1440SylowFive
public import Mathlib.GroupTheory.Subgroup.Simple

import Erdos1160.OrderOneHundredEightyNoFullFive
import Erdos1160.Order720SimpleNormal
import Erdos1160.SolvableRadical
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The proper normal subgroups of radical-free groups of order 1440
-/

@[expose] public section

open Equiv Subgroup
open scoped IsMulCommutative

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem order1440_sylow_five_le_of_normal_of_five_dvd [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (N : Subgroup G) [N.Normal]
    (h5 : 5 ∣ Nat.card N) (P : Sylow 5 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 5 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 5 * 5 ∣ 1440) (hm ▸ Nat.mul_dvd_mul h5 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)).1
  have hRd : Nat.card R ∣ 5 := by
    rw [← hP]
    exact (P : Subgroup G).card_map_dvd f
  have hR : Nat.card R = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.prime_five.coprime_iff_not_dvd.mpr hQ)
      hRd R.card_subgroup_dvd_card
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

/-- A proper nontrivial normal subgroup of a radical-free group of order
1440 has order 360 or 720. -/
theorem order1440_proper_normal_card [Fact (Nat.Prime 5)] (hG : Nat.card G = 1440)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hNt : N ≠ ⊤) :
    Nat.card N = 360 ∨ Nat.card N = 720 := by
  have hd : Nat.card N ∣ 1440 := hG ▸ N.card_subgroup_dvd_card
  have h5 : 5 ∣ Nat.card N := by
    by_contra h
    exact hN (hrad N inferInstance (order1440_dvd_isSolvable_of_five_not_dvd hd h))
  have hle (P : Sylow 5 G) : (P : Subgroup G) ≤ N :=
    order1440_sylow_five_le_of_normal_of_five_dvd hG N h5 P
  let f (P : Sylow 5 G) : Sylow 5 N := P.subtype (hle P)
  have hfi : Function.Injective f := fun _ _ => Sylow.subtype_injective
  have hfs : Function.Surjective f := by
    intro Q
    obtain ⟨P, hP⟩ := Q.exists_comap_subtype_eq
    refine ⟨P, Sylow.ext ?_⟩
    change (P : Subgroup G).comap N.subtype = (Q : Subgroup N)
    exact hP
  have hS : Nat.card (Sylow 5 N) = 36 :=
    (Nat.card_eq_of_bijective f ⟨hfi, hfs⟩).symm.trans (order1440_radical_free_card_sylow_five hG hrad)
  let P : Sylow 5 G := default
  let Q := f P
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)).1
  have hQ : Nat.card Q = 5 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle P)).toEquiv).trans hP
  have hdiv : 180 ∣ Nat.card N := by
    have hi : 36 ∣ Q.index := hS ▸ Q.card_dvd_index
    have hm : 5 * Q.index = Nat.card N :=
      (congrArg (fun n : ℕ => n * Q.index) hQ.symm).trans Q.card_mul_index
    exact hm ▸ Nat.mul_dvd_mul_left 5 hi
  have hlt : Nat.card N < 1440 := by
    have h := Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top hNt)
    rwa [Subgroup.card_top, hG] at h
  obtain ⟨k, hk⟩ := hdiv
  have hk8 : k ∣ 8 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 180)).mp (hk ▸ hd)
  have hk0 : 0 < k := by
    have hpos : 0 < Nat.card N := Nat.card_pos
    omega
  have hklt : k < 8 := by omega
  have ht : ∀ n : Fin 8, n.val ∣ 8 → 0 < n.val →
      n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by decide +kernel
  have hcases : k = 1 ∨ k = 2 ∨ k = 4 := ht ⟨k, hklt⟩ hk8 hk0
  have hcases' : Nat.card N = 180 ∨ Nat.card N = 360 ∨ Nat.card N = 720 := by omega
  rcases hcases' with h | h | h
  · exact (card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty h hS).elim
  · exact Or.inl h
  · exact Or.inr h

private theorem order1440_solvableRadical_characteristic : (solvableRadical G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  let R := solvableRadical G
  let S := R.map e.toMonoidHom
  let : S.Normal := (inferInstance : R.Normal).map _ e.surjective
  let : Group.IsSolvable S := Group.isSolvable_of_surjective (e.toMonoidHom.subgroupMap_surjective R)
  exact le_solvableRadical S

private theorem order1440_normal_subgroup_no_solvable_normal_subgroup
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] : ∀ K : Subgroup N, K.Normal → Group.IsSolvable K → K = ⊥ := by
  let R := solvableRadical N
  let : R.Characteristic := order1440_solvableRadical_characteristic
  let S := R.map N.subtype
  let e := R.equivMapOfInjective N.subtype N.subtype_injective
  let : Group.IsSolvable S := Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  have hR : R = ⊥ := (Subgroup.map_eq_bot_iff_of_injective R N.subtype_injective).mp
    (hrad S inferInstance inferInstance)
  intro K hKn hKs
  let : K.Normal := hKn
  let : Group.IsSolvable K := hKs
  exact le_bot_iff.mp (hR ▸ le_solvableRadical K)

omit [Finite G] in
private theorem order1440_commutator_card_of_symmetric_six (e : G ≃* Perm (Fin 6)) :
    Nat.card (commutator G) = 360 := by
  have hmap : (commutator G).map e.toMonoidHom = alternatingGroup (Fin 6) :=
    (map_commutator_of_surjective e.surjective).trans
      (alternatingGroup.commutator_perm_eq (by rw [Nat.card_fin]; decide))
  rw [← Subgroup.card_map_of_injective (K := commutator G) (f := e.toMonoidHom) e.injective, hmap,
    nat_card_alternatingGroup, Nat.card_fin]
  decide

private theorem order1440_commutator_card_of_normal_360 (hG : Nat.card G = 720)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 360) : Nat.card (commutator G) = 360 := by
  let : IsSimpleGroup K := order720_normal_360_isSimpleGroup hrad K hK
  have hcommK : commutator K = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator K) with h | h
    · let : IsMulCommutative K := (commutator_eq_bot_iff K).mp h
      have hb := hrad K inferInstance inferInstance
      rw [hb, Subgroup.card_bot] at hK
      contradiction
    · exact h
  have hcommG : K ≤ commutator G := by
    have h := Subgroup.commutator_mono (le_top : K ≤ ⊤) (le_top : K ≤ ⊤)
    rwa [← K.map_subtype_commutator, hcommK, Subgroup.map_top, K.range_subtype] at h
  have hQ : Nat.card (G ⧸ K) = 2 := by
    have h := K.card_mul_index
    rw [K.index_eq_card, hK, hG] at h
    omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hGcomm : commutator G ≤ K :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (isCyclic_of_prime_card hQ).isMulCommutative
  rw [le_antisymm hGcomm hcommG, hK]

/-- A proper nontrivial normal subgroup of a radical-free group of order 1440
supplies a normal simple subgroup of order 360 or 720. -/
theorem order1440_exists_normal_simple_of_proper_normal [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hNt : N ≠ ⊤) :
    ∃ S : Subgroup G, S.Normal ∧ IsSimpleGroup S ∧ (Nat.card S = 360 ∨ Nat.card S = 720) := by
  rcases order1440_proper_normal_card hG hrad N hN hNt with h360 | h720
  · exact ⟨N, inferInstance, order720_normal_360_isSimpleGroup hrad N h360, Or.inl h360⟩
  have hradN := order1440_normal_subgroup_no_solvable_normal_subgroup hrad N
  rcases order720_radical_free_cases h720 hradN with h | hs | ⟨K, hKn, hK⟩
  · obtain ⟨e⟩ := h
    let S := (commutator N).map N.subtype
    have hS := (Subgroup.card_subtype N (commutator N)).trans
      (order1440_commutator_card_of_symmetric_six e)
    let : S.Normal := inferInstance
    exact ⟨S, inferInstance, order720_normal_360_isSimpleGroup hrad S hS, Or.inl hS⟩
  · exact ⟨N, inferInstance, hs, Or.inr h720⟩
  · let : K.Normal := hKn
    let S := (commutator N).map N.subtype
    have hS := (Subgroup.card_subtype N (commutator N)).trans
      (order1440_commutator_card_of_normal_360 h720 hradN K hK)
    let : S.Normal := inferInstance
    exact ⟨S, inferInstance, order720_normal_360_isSimpleGroup hrad S hS, Or.inl hS⟩

end Erdos1160

/-- info: 'Erdos1160.order1440_exists_normal_simple_of_proper_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1440_exists_normal_simple_of_proper_normal
