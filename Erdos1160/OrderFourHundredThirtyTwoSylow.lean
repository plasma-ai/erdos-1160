module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# The Sylow three action at order four hundred thirty-two

There are one, four, or sixteen Sylow three subgroups. In the four-point
case the image is alternating or symmetric, and the kernel has a
characteristic subgroup of order nine.
-/

@[expose] public section

namespace Erdos1160

open Equiv

private abbrev sylowActionKernel (G : Type*) [Group G] (p : ℕ) :=
  (MulAction.toPermHom G (Sylow p G)).ker

private theorem sylowActionKernel_le_normalizer {G : Type*} [Group G] {p : ℕ} (P : Sylow p G) :
    sylowActionKernel G p ≤ Subgroup.normalizer (P : Set G) := by
  intro x hx
  apply Sylow.smul_eq_iff_mem_normalizer.mp
  exact congrArg (fun v : Perm (Sylow p G) => v P) (MonoidHom.mem_ker.mp hx)

private theorem map_sylowActionKernel_sylow_le {G : Type*} [Group G] {p : ℕ}
    (R : Sylow p (sylowActionKernel G p)) (P : Sylow p G) :
    (R : Subgroup (sylowActionKernel G p)).map (sylowActionKernel G p).subtype ≤ P := by
  let K := sylowActionKernel G p
  let T := (R : Subgroup K).map K.subtype
  have hle : T ≤ Subgroup.normalizer (P : Set G) :=
    (Subgroup.map_subtype_le R.toSubgroup).trans (sylowActionKernel_le_normalizer P)
  have h := (R.isPGroup'.map K.subtype).inf_normalizer_sylow P
  rwa [inf_eq_left.mpr hle, eq_comm, inf_eq_left] at h

private theorem sylowActionKernel_sylow_characteristic {G : Type*} [Group G] {p : ℕ}
    (R : Sylow p (sylowActionKernel G p)) : (R : Subgroup (sylowActionKernel G p)).Characteristic := by
  let K := sylowActionKernel G p
  let : Subsingleton (Sylow p K) := ⟨fun S T => by
    obtain ⟨P, hP⟩ := T.exists_comap_subtype_eq
    have hST : (S : Subgroup K) ≤ T := by
      rw [← hP]
      exact Subgroup.map_le_iff_le_comap.mp (map_sylowActionKernel_sylow_le S P)
    exact (Sylow.ext (S.is_maximal' T.isPGroup' hST)).symm⟩
  exact R.characteristic_of_subsingleton

private theorem sylow_order_not_dvd_card_action_kernel {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (hcount : 1 < Nat.card (Sylow p G)) : ¬ p ^ a ∣ Nat.card (sylowActionKernel G p) := by
  classical
  let K := sylowActionKernel G p
  intro hdiv
  let R : Sylow p K := Classical.choice inferInstance
  let T := (R : Subgroup K).map K.subtype
  have hR : p ^ a ≤ Nat.card R :=
    Nat.le_of_dvd Nat.card_pos (R.pow_dvd_card_of_pow_dvd_card hdiv)
  have hT : Nat.card T = Nat.card R := Subgroup.card_map_of_injective K.subtype_injective
  have heq (P : Sylow p G) : T = P := by
    apply Subgroup.eq_of_le_of_card_ge (map_sylowActionKernel_sylow_le R P)
    rw [hcard P, hT]
    exact hR
  let : Subsingleton (Sylow p G) := ⟨fun P Q => Sylow.ext ((heq P).symm.trans (heq Q))⟩
  exact (not_le_of_gt hcount) (Finite.card_le_one_iff_subsingleton.mpr inferInstance)

private theorem sylow_three_card_order_four_hundred_thirty_two {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 432) (P : Sylow 3 G) :
    Nat.card P = 27 ∧ P.index = 16 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 16) hG (by decide)

private theorem sylow_three_count_order_four_hundred_thirty_two {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 432) :
    Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 := by
  let P : Sylow 3 G := Classical.choice inferInstance
  have hd : Nat.card (Sylow 3 G) ∣ 16 :=
    (sylow_three_card_order_four_hundred_thirty_two hG P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  have hb := Nat.le_of_dvd (by decide : 0 < 16) hd
  interval_cases h : Nat.card (Sylow 3 G)
  all_goals norm_num [h, Nat.ModEq] at *

/-- With four Sylow three subgroups, an order-432 group has a normal subgroup
of order nine and an alternating or symmetric quotient on four points. -/
theorem order_four_hundred_thirty_two_four_sylow_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 432) (hc : Nat.card (Sylow 3 G) = 4) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) ∧
      ((∃ f : G →* alternatingGroup (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 36) ∨
        (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 18)) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let u := MulAction.toPermHom G (Sylow 3 G)
  let K := sylowActionKernel G 3
  let e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = K := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hfour : 4 ∣ Nat.card f.range := by
    have hle : f.ker ≤ Subgroup.normalizer (P : Set G) :=
      hker.symm ▸ sylowActionKernel_le_normalizer P
    have hi := Subgroup.index_dvd_of_le hle
    rwa [← P.card_eq_index_normalizer, hc, Subgroup.index_ker f] at hi
  have hKnd : ¬ 27 ∣ Nat.card K := sylow_order_not_dvd_card_action_kernel (a := 3)
    (fun Q => (sylow_three_card_order_four_hundred_thirty_two hG Q).1) (by rw [hc]; decide)
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hdiv : Nat.card f.range ∣ 24 := hS ▸ f.range.card_subgroup_dvd_card
  have hb := Nat.le_of_dvd (by decide : 0 < 24) hdiv
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hker, hG] at hprod
  have hcases : Nat.card f.range = 4 ∨ Nat.card f.range = 8 ∨
      Nat.card f.range = 12 ∨ Nat.card f.range = 24 := by
    interval_cases hr : Nat.card f.range
    all_goals norm_num [hr] at *
  have hcases' : Nat.card f.range = 12 ∨ Nat.card f.range = 24 := by
    rcases hcases with hr | hr | hr | hr
    · rw [hr] at hprod
      exact (hKnd (by rw [show Nat.card K = 108 by omega]; decide)).elim
    · rw [hr] at hprod
      exact (hKnd (by rw [show Nat.card K = 54 by omega]; decide)).elim
    · exact Or.inl hr
    · exact Or.inr hr
  have hKcard : Nat.card K = 36 ∨ Nat.card K = 18 := by
    rcases hcases' with hr | hr <;> rw [hr] at hprod <;> omega
  let R : Sylow 3 K := Classical.choice inferInstance
  have hR : Nat.card R = 9 := by
    rcases hKcard with h | h
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 4) h (by decide)).1
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 2) h (by decide)).1
  let : K.Normal := inferInstanceAs (u.ker.Normal)
  let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
  have hnormal : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9 :=
    ⟨(R : Subgroup K).map K.subtype, inferInstance,
      (Subgroup.card_map_of_injective K.subtype_injective).trans hR⟩
  refine ⟨hnormal, ?_⟩
  rcases hcases' with hr | hr
  · have hindex := f.range.card_mul_index
    rw [hS, hr] at hindex
    have hAlt : f.range = alternatingGroup (Fin 4) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
    let v := (MulEquiv.subgroupCongr hAlt).toMonoidHom.comp f.rangeRestrict
    have hv : Function.Surjective v := (MulEquiv.subgroupCongr hAlt).surjective.comp f.rangeRestrict_surjective
    have hvker : v.ker = f.ker := by
      ext x
      change MulEquiv.subgroupCongr hAlt (f.rangeRestrict x) = 1 ↔ f x = 1
      rw [← map_one (MulEquiv.subgroupCongr hAlt), (MulEquiv.subgroupCongr hAlt).injective.eq_iff]
      exact Subtype.ext_iff
    rw [hr] at hprod
    exact Or.inl ⟨v, hv, by rw [hvker, hker]; omega⟩
  · have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (hr.trans hS.symm)
    rw [hr] at hprod
    exact Or.inr ⟨f, MonoidHom.range_eq_top.mp htop, by rw [hker]; omega⟩

/-- An order-432 group has a normal subgroup of order three, nine, or
twenty-seven, or acts faithfully on its sixteen Sylow three subgroups. -/
theorem order_four_hundred_thirty_two_sylow_three_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 432) :
    (∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 9 ∨ Nat.card N = 27)) ∨
      (Nat.card (Sylow 3 G) = 16 ∧ ∃ f : G →* Perm (Fin 16), Function.Injective f ∧
        ∀ i j, ∃ g : G, f g i = j) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  rcases sylow_three_count_order_four_hundred_thirty_two hG with hc | hc | hc
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, Or.inr (Or.inr
      (sylow_three_card_order_four_hundred_thirty_two hG P).1)⟩
  · obtain ⟨N, hN, hcard⟩ := (order_four_hundred_thirty_two_four_sylow_three hG hc).1
    exact Or.inl ⟨N, hN, Or.inr (Or.inl hcard)⟩
  let u := MulAction.toPermHom G (Sylow 3 G)
  let K := sylowActionKernel G 3
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 27 := by
    have hi := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at hi
    omega
  have hKdvd : Nat.card K ∣ 27 := hNcard ▸ Subgroup.card_dvd_of_le (sylowActionKernel_le_normalizer P)
  have hKnd : ¬ 27 ∣ Nat.card K := sylow_order_not_dvd_card_action_kernel (a := 3)
    (fun Q => (sylow_three_card_order_four_hundred_thirty_two hG Q).1) (by rw [hc]; decide)
  have hKcases : Nat.card K = 1 ∨ Nat.card K = 3 ∨ Nat.card K = 9 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 27) hKdvd
    interval_cases h : Nat.card K
    all_goals norm_num [h] at *
  rcases hKcases with hK | hK | hK
  · let e : Sylow 3 G ≃ Fin 16 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
    let f := e.permCongrHom.toMonoidHom.comp u
    have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp (K.eq_bot_of_card_eq hK)
    have htrans (i j : Fin 16) : ∃ g : G, f g i = j := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm i) (e.symm j)
      refine ⟨g, ?_⟩
      change e (g • e.symm i) = j
      rw [hg, e.apply_symm_apply]
    exact Or.inr ⟨hc, f, e.permCongrHom.injective.comp hu, htrans⟩
  · exact Or.inl ⟨K, inferInstanceAs (u.ker.Normal), Or.inl hK⟩
  · exact Or.inl ⟨K, inferInstanceAs (u.ker.Normal), Or.inr (Or.inl hK)⟩

/-- info: 'Erdos1160.order_four_hundred_thirty_two_sylow_three_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_four_hundred_thirty_two_sylow_three_cases

end Erdos1160
