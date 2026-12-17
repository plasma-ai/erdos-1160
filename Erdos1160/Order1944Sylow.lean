module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import all Erdos1160.OrderFourHundredThirtyTwoSylow
import Erdos1160.ThirdLayerCommutatorPairing

/-!
# The Sylow three action at order 1944

If the Sylow three subgroup is nonnormal, the group acts on its four
Sylow three subgroups. The image is symmetric or alternating. The
alternating case gives a central extension of the alternating group by a
group of order two after factoring out a normal subgroup of order 81.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem card_sylow_three_order1944 {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 1944) (P : Sylow 3 G) :
    Nat.card P = 243 ∧ P.index = 8 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 8) hG (by decide)

private theorem card_comap_klein_four_of_card_twenty_four
    {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 24)
    (π : Q →* alternatingGroup (Fin 4)) (hπ : Function.Surjective π) :
    Nat.card ((alternatingGroup.kleinFour (Fin 4)).comap π) = 8 := by
  let V := alternatingGroup.kleinFour (Fin 4)
  let T := V.comap π
  have hindex : T.index = 3 := by
    change (V.comap π).index = 3
    rw [V.index_comap_of_surjective hπ]
    have h := V.card_mul_index
    rw [show Nat.card V = 4 from alternatingGroup.kleinFour_card_of_card_eq_four (by simp),
      alternatingGroup.card_of_card_eq_four (by simp)] at h
    omega
  have h := T.card_mul_index
  rw [hindex, hQ] at h
  change Nat.card T = 8
  omega

private theorem exists_normal_sylow_two_of_card_twenty_four
    {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 24)
    (π : Q →* alternatingGroup (Fin 4)) (hπ : Function.Surjective π) :
    ∃ P : Sylow 2 Q, (P : Subgroup Q).Normal := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := alternatingGroup.kleinFour (Fin 4)
  let : V.Normal := alternatingGroup.normal_kleinFour (by simp)
  let T := V.comap π
  have hT : Nat.card T = 8 := card_comap_klein_four_of_card_twenty_four hQ π hπ
  let P := Sylow.ofCard (p := 2) T (by rw [hT, hQ]; decide +kernel)
  exact ⟨P, inferInstanceAs T.Normal⟩

/-- A nonnormal Sylow three subgroup at order 1944 gives a symmetric quotient
with kernel of order 81, or an order-24 quotient that is a central double
cover of the alternating group and has a normal Sylow two subgroup. -/
theorem order1944_of_nonnormal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1944) (P : Sylow 3 G) (hP : ¬ (P : Subgroup G).Normal) :
    (∃ π : G →* Perm (Fin 4), Function.Surjective π ∧ Nat.card π.ker = 81) ∨
      ∃ (N : Subgroup G) (_ : N.Normal), Nat.card N = 81 ∧ Nat.card (G ⧸ N) = 24 ∧
        (∃ T : Sylow 2 (G ⧸ N), (T : Subgroup (G ⧸ N)).Normal) ∧
        ∃ π : (G ⧸ N) →* alternatingGroup (Fin 4), Function.Surjective π ∧
          Nat.card π.ker = 2 ∧ π.ker ≤ Subgroup.center (G ⧸ N) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : Nat.card (Sylow 3 G) = 4 := by
    have hd : Nat.card (Sylow 3 G) ∣ 8 :=
      (card_sylow_three_order1944 hG P).2 ▸ P.card_dvd_index
    have hm := card_sylow_modEq_one 3 G
    have hne : Nat.card (Sylow 3 G) ≠ 1 := fun h => hP (by
      let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact P.normal_of_subsingleton)
    have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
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
  have hKnd : ¬ 243 ∣ Nat.card K := sylow_order_not_dvd_card_action_kernel (a := 5)
    (fun Q => (card_sylow_three_order1944 hG Q).1) (by rw [hc]; decide)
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
      exact (hKnd (by rw [show Nat.card K = 486 by omega]; decide)).elim
    · rw [hr] at hprod
      exact (hKnd (by rw [show Nat.card K = 243 by omega])).elim
    · exact Or.inl hr
    · exact Or.inr hr
  rcases hcases' with hr | hr
  · have hindex := f.range.card_mul_index
    rw [hS, hr] at hindex
    have hAlt : f.range = alternatingGroup (Fin 4) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
    let j := MulEquiv.subgroupCongr hAlt
    let v := j.toMonoidHom.comp f.rangeRestrict
    have hv : Function.Surjective v := j.surjective.comp f.rangeRestrict_surjective
    have hvker : v.ker = K := by
      rw [← hker]
      ext x
      change j (f.rangeRestrict x) = 1 ↔ f x = 1
      rw [← j.map_one, j.injective.eq_iff]
      exact Subtype.ext_iff
    have hKcard : Nat.card K = 162 := by rw [hr] at hprod; omega
    let R : Sylow 3 K := Classical.choice inferInstance
    have hR : Nat.card R = 81 :=
      (sylow_card_index_of_card_eq_prime_pow_mul R (a := 4) (k := 2) hKcard (by decide)).1
    let : K.Normal := inferInstanceAs (u.ker.Normal)
    let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
    let N := (R : Subgroup K).map K.subtype
    let hNnormal : N.Normal := inferInstance
    have hN : Nat.card N = 81 :=
      (Subgroup.card_map_of_injective K.subtype_injective).trans hR
    have hQ : Nat.card (G ⧸ N) = 24 := by
      have h := N.card_mul_index
      rw [N.index_eq_card, hN, hG] at h
      omega
    have hle : N ≤ v.ker := hvker.symm ▸ Subgroup.map_subtype_le (R : Subgroup K)
    let π := QuotientGroup.lift N v hle
    have hπ : Function.Surjective π := by
      intro x
      obtain ⟨y, hy⟩ := hv x
      exact ⟨QuotientGroup.mk' N y, hy⟩
    have hπker : Nat.card π.ker = 2 := by
      have h := Subgroup.card_ker_mul_card_of_surjective hπ
      rw [alternatingGroup.card_of_card_eq_four (by simp), hQ] at h
      omega
    exact Or.inr ⟨N, hNnormal, hN, hQ, exists_normal_sylow_two_of_card_twenty_four hQ π hπ,
      π, hπ, hπker, normal_card_two_le_center _ hπker⟩
  · have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (hr.trans hS.symm)
    rw [hr] at hprod
    exact Or.inl ⟨f, MonoidHom.range_eq_top.mp htop, by rw [hker]; omega⟩

/-- info: 'Erdos1160.order1944_of_nonnormal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1944_of_nonnormal_three

end Erdos1160
