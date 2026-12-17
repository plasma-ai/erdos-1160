module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Sylow action at order seventy-two

The action of a group with four Sylow three subgroups has alternating or
symmetric image on those four subgroups.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

private theorem sylow_three_count_of_order_seventy_two {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 72)
    (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) :
    Nat.card (Sylow 3 G) = 4 := by
  let P : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := 8) hG (by decide)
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

private theorem not_nine_dvd_sylow_three_action_kernel {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 72) (hc : Nat.card (Sylow 3 G) = 4) :
    ¬ 9 ∣ Nat.card (MulAction.toPermHom G (Sylow 3 G)).ker := by
  classical
  let K := (MulAction.toPermHom G (Sylow 3 G)).ker
  intro hd
  have hK (P : Sylow 3 G) : K ≤ Subgroup.normalizer (P : Set G) := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 3 G) => v P) (MonoidHom.mem_ker.mp hx)
  let P : Sylow 3 G := Classical.choice inferInstance
  have hH : Nat.card (Subgroup.normalizer (P : Set G)) = 18 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKd : Nat.card K ∣ 18 := hH ▸ Subgroup.card_dvd_of_le (hK P)
  have hcards : Nat.card K = 9 ∨ Nat.card K = 18 := by
    change 9 ∣ Nat.card K at hd
    have hb := Nat.le_of_dvd (by decide : 0 < 18) hKd
    interval_cases h : Nat.card K <;> norm_num [h] at *
  let R : Sylow 3 K := Classical.choice inferInstance
  have hR : Nat.card R = 9 := by
    rcases hcards with h | h
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 1) h (by decide)).1
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 2) h (by decide)).1
  let S := (R : Subgroup K).map K.subtype
  have hSP : IsPGroup 3 S := R.isPGroup'.map K.subtype
  have hS : Nat.card S = 9 := (Subgroup.card_map_of_injective K.subtype_injective).trans hR
  have hSP_eq (P' : Sylow 3 G) : S = P' := by
    have hle : S ≤ Subgroup.normalizer (P' : Set G) := (Subgroup.map_subtype_le R.toSubgroup).trans (hK P')
    have h := hSP.inf_normalizer_sylow P'
    rw [inf_eq_left.mpr hle, eq_comm, inf_eq_left] at h
    have hP' : Nat.card P' = 9 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P' (a := 2) (k := 8) hG (by decide)).1
    exact Subgroup.eq_of_le_of_card_ge h (hP'.trans hS.symm).le
  let : Subsingleton (Sylow 3 G) := ⟨fun P' P'' => Sylow.ext ((hSP_eq P').symm.trans (hSP_eq P''))⟩
  have h := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 G))
  omega

/-- The Sylow three action of an order-seventy-two group without a normal
Sylow three subgroup surjects onto A4 with kernel of order six or onto S4
with kernel of order three. -/
theorem order_seventy_two_sylow_three_action {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 72) (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) :
    (∃ f : G →* alternatingGroup (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 6) ∨
      (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 3) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hc := sylow_three_count_of_order_seventy_two hG hN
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
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 18 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKdvd : Nat.card f.ker ∣ 18 := by
    rw [hker, ← hNcard]
    exact Subgroup.card_dvd_of_le hker_le
  have hnot : ¬ 9 ∣ Nat.card f.ker := hker ▸ not_nine_dvd_sylow_three_action_kernel hG hc
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hle : Nat.card f.range ≤ 24 := hS ▸
    Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  have hK : Nat.card f.ker = 3 ∨ Nat.card f.ker = 6 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 18) hKdvd
    interval_cases h : Nat.card f.ker
    all_goals norm_num [h] at *
    all_goals omega
  rcases hK with hK | hK
  · rw [hK] at hprod
    have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (by omega)
    exact Or.inr ⟨f, MonoidHom.range_eq_top.mp htop, hK⟩
  · rw [hK] at hprod
    have hindex := f.range.card_mul_index
    rw [hS, show Nat.card f.range = 12 by omega] at hindex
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

/-- info: 'Erdos1160.order_seventy_two_sylow_three_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_seventy_two_sylow_three_action

end Erdos1160
