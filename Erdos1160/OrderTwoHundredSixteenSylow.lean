module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.IndexNormal

/-!
# The Sylow three action at order two hundred sixteen

If the Sylow three subgroup is nonnormal, conjugation on its four
conjugates gives a quotient isomorphic to A4 or S4.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

private theorem normal_three_power_in_normal_subgroup {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (N : Subgroup G) [N.Normal] {a k : ℕ}
    (hN : Nat.card N = 3 ^ a * k) (hk : k = 1 ∨ k = 2) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 3 ^ a ∧ K ≤ N := by
  let P : Sylow 3 N := Classical.choice inferInstance
  have hk' : ¬ 3 ∣ k := by rcases hk with rfl | rfl <;> decide
  obtain ⟨hP, hIndex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hN hk'
  have hNorm : (P : Subgroup N).Normal := by
    rcases hk with rfl | rfl
    · exact Subgroup.normal_of_index_eq_one hIndex
    · exact Subgroup.normal_of_index_eq_two hIndex
  let : (P : Subgroup N).Characteristic := Sylow.characteristic_of_normal P hNorm
  exact ⟨(P : Subgroup N).map N.subtype, inferInstance,
    (Subgroup.card_map_of_injective N.subtype_injective).trans hP,
    Subgroup.map_subtype_le _⟩

private theorem sylow_three_count_of_order_two_hundred_sixteen {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 216)
    (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) :
    Nat.card (Sylow 3 G) = 4 := by
  let P : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 3) (k := 8) hG (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 8 := hi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hc : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.1 hc.le
    exact (hN ⟨P, P.normal_of_subsingleton, hP⟩).elim
  · exact hc

/-- The Sylow three action of a group of order 216 with nonnormal Sylow
three gives an alternating quotient with kernel of order 18 or a symmetric
quotient with kernel of order nine. -/
theorem order_two_hundred_sixteen_sylow_three_action {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 216) (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) :
    (∃ f : G →* alternatingGroup (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 18) ∨
      (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 9) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hc := sylow_three_count_of_order_two_hundred_sixteen hG hN
  let u := MulAction.toPermHom G (Sylow 3 G)
  let e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hker_le : u.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 3 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hNormCard : Nat.card (Subgroup.normalizer (P : Set G)) = 54 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKdvd : Nat.card f.ker ∣ 54 := by
    rw [hker, ← hNormCard]
    exact Subgroup.card_dvd_of_le hker_le
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hRd : Nat.card f.range ∣ 24 := hS ▸ f.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  have hR4 : 4 ∣ Nat.card f.range := by
    obtain ⟨d, hd⟩ := hKdvd
    refine ⟨d, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.ker)) ?_⟩
    rw [hprod, mul_left_comm, ← hd]
    decide
  have hR : Nat.card f.range = 4 ∨ Nat.card f.range = 8 ∨
      Nat.card f.range = 12 ∨ Nat.card f.range = 24 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 24) hRd
    interval_cases h : Nat.card f.range <;> norm_num [h] at *
  rcases hR with hR | hR | hR | hR
  · have hK : Nat.card f.ker = 3 ^ 3 * 2 := by rw [hR] at hprod; omega
    obtain ⟨K, hKN, hKc, _⟩ := normal_three_power_in_normal_subgroup f.ker hK (Or.inr rfl)
    exact (hN ⟨K, hKN, hKc⟩).elim
  · have hK : Nat.card f.ker = 3 ^ 3 * 1 := by rw [hR] at hprod; omega
    obtain ⟨K, hKN, hKc, _⟩ := normal_three_power_in_normal_subgroup f.ker hK (Or.inl rfl)
    exact (hN ⟨K, hKN, hKc⟩).elim
  · rw [hR] at hprod
    have hK : Nat.card f.ker = 18 := by omega
    have hindex := f.range.card_mul_index
    rw [hR, hS] at hindex
    have hAlt : f.range = alternatingGroup (Fin 4) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
    let v := (MulEquiv.subgroupCongr hAlt).toMonoidHom.comp f.rangeRestrict
    have hv : Function.Surjective v :=
      (MulEquiv.subgroupCongr hAlt).surjective.comp f.rangeRestrict_surjective
    have hvker : v.ker = f.ker := by
      ext x
      change MulEquiv.subgroupCongr hAlt (f.rangeRestrict x) = 1 ↔ f x = 1
      rw [← map_one (MulEquiv.subgroupCongr hAlt), (MulEquiv.subgroupCongr hAlt).injective.eq_iff]
      exact Subtype.ext_iff
    exact Or.inl ⟨v, hv, hvker ▸ hK⟩
  · rw [hR] at hprod
    have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (hR.trans hS.symm)
    exact Or.inr ⟨f, MonoidHom.range_eq_top.mp htop, by omega⟩

end Erdos1160

/-- info: 'Erdos1160.order_two_hundred_sixteen_sylow_three_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_two_hundred_sixteen_sylow_three_action
