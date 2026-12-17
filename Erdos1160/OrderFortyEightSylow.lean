module

public import Erdos1160.PrimeSylowElements
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Sylow cases at order forty-eight

Sixteen Sylow three subgroups account for all elements outside a Sylow two
subgroup. Four Sylow three subgroups give a permutation action whose image
is alternating or symmetric.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- If the elements whose order differs from `p` can just fill a Sylow `q`
subgroup, every Sylow `q` subgroup has the same carrier. -/
theorem sylow_normal_of_card_orderOf_ne_le {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q) (Q : Sylow q G)
    (h : Nat.card {g : G // orderOf g ≠ p} ≤ Nat.card Q) : (Q : Subgroup G).Normal := by
  let A : Set G := {g | orderOf g ≠ p}
  have he (R : Sylow q G) : (R : Set G) = A := by
    have hsub : (R : Set G) ⊆ A := by
      intro x hx horder
      obtain ⟨n, hn⟩ := R.isPGroup'.exists_orderOf_dvd_pow (⟨x, hx⟩ : R)
      rw [← Subgroup.orderOf_coe (⟨x, hx⟩ : R), horder] at hn
      exact hpq (((Nat.dvd_prime (Fact.out : q.Prime)).mp (hp.dvd_of_dvd_pow hn)).resolve_left hp.ne_one)
    apply Set.eq_of_subset_of_ncard_le hsub
    change Nat.card {g : G // orderOf g ≠ p} ≤ Nat.card R
    exact h.trans (Nat.card_congr (Q.equiv R).toEquiv).le
  let : Subsingleton (Sylow q G) := ⟨fun R S => Sylow.ext (SetLike.coe_injective ((he R).trans (he S).symm))⟩
  exact Q.normal_of_subsingleton

private theorem order_forty_eight_of_four_sylow_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 48) [Fact (Nat.Prime 3)] (P : Sylow 3 G)
    (hc : Nat.card (Sylow 3 G) = 4) :
    (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 16) ∨
      (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 2) := by
  classical
  let u := MulAction.toPermHom G (Sylow 3 G)
  let e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hker_le (Q : Sylow 3 G) : u.ker ≤ Subgroup.normalizer (Q : Set G) := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 3 G) => v Q) (MonoidHom.mem_ker.mp hx)
  have hnot : ¬ 3 ∣ Nat.card u.ker := by
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := u.ker) 3 hdvd
    let R : Subgroup G := Subgroup.zpowers (x : G)
    have hRcard : Nat.card R = 3 := (Nat.card_zpowers (x : G)).trans ((Subgroup.orderOf_coe x).trans hx)
    have hRP : IsPGroup 3 R := IsPGroup.of_card (by simpa using hRcard : Nat.card R = 3 ^ 1)
    have hRQ (Q : Sylow 3 G) : R ≤ Q := by
      have hle : R ≤ Subgroup.normalizer (Q : Set G) := (Subgroup.zpowers_le.mpr x.property).trans (hker_le Q)
      have hi := hRP.inf_normalizer_sylow Q
      rwa [inf_eq_left.mpr hle, eq_comm, inf_eq_left] at hi
    have hR_eq (Q : Sylow 3 G) : R = Q := Subgroup.eq_of_le_of_card_ge (hRQ Q) (by
      have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 16) (by simpa using hG) (by decide)).1
      simpa only [pow_one, hRcard] using hQ.le)
    let : Subsingleton (Sylow 3 G) := ⟨fun Q Q' => Sylow.ext ((hR_eq Q).symm.trans (hR_eq Q'))⟩
    have hb := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 G))
    omega
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 12 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKdvd : Nat.card f.ker ∣ 12 := by
    rw [hker, ← hNcard]
    exact Subgroup.card_dvd_of_le (hker_le P)
  rw [← hker] at hnot
  have hK : Nat.card f.ker = 1 ∨ Nat.card f.ker = 2 ∨ Nat.card f.ker = 4 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 12) hKdvd
    interval_cases h : Nat.card f.ker
    all_goals norm_num [h] at *
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  rcases hK with hK | hK | hK
  · rw [hK, one_mul] at hprod
    have hle := Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
    rw [hS] at hle
    omega
  · rw [hK] at hprod
    have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (by omega)
    exact Or.inr ⟨f, MonoidHom.range_eq_top.mp htop, hK⟩
  · rw [hK] at hprod
    have hindex := f.range.card_mul_index
    rw [hS, show Nat.card f.range = 12 by omega] at hindex
    have hAlt : f.range = alternatingGroup (Fin 4) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
    let v := (MulEquiv.subgroupCongr hAlt).toMonoidHom.comp f.rangeRestrict
    have hv : Function.Surjective v := (MulEquiv.subgroupCongr hAlt).surjective.comp f.rangeRestrict_surjective
    let L := alternatingGroup.kleinFour (Fin 4)
    let H := L.comap v
    let : L.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
    have hLcard : Nat.card L = 4 := (alternatingGroup.kleinFour_isKleinFour (by simp)).card_four
    have hLindex := L.card_mul_index
    rw [hLcard, alternatingGroup.card_of_card_eq_four (by simp)] at hLindex
    have hHindex : H.index = L.index := L.index_comap_of_surjective hv
    have hH := H.card_mul_index
    rw [hHindex, show L.index = 3 by omega, hG] at hH
    exact Or.inl ⟨H, inferInstance, by omega⟩

/-- Every group of order forty-eight has a normal Sylow subgroup or a
quotient isomorphic to the symmetric group on four letters with kernel of order two. -/
theorem order_forty_eight_sylow_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 48) : (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3) ∨
      (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 16) ∨
      (∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 2) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hP (R : Sylow 3 G) : Nat.card R = 3 ∧ R.index = 16 := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) (by simpa using hG) (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 16 := (hP P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  have hb := Nat.le_of_dvd (by decide : 0 < 16) hd
  have hc : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 := by
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
  rcases hc with hc | hc | hc
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.1 hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · exact Or.inr (order_forty_eight_of_four_sylow_three hG P hc)
  · let Q : Sylow 2 G := Classical.choice inferInstance
    have hQ : Nat.card Q = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 4) (k := 3) hG (by decide)).1
    have hlo := sylow_card_mul_pred_le_card_orderOf (fun R => (hP R).1)
    rw [hc] at hlo
    have hadd := Set.ncard_add_ncard_compl ({g : G | orderOf g = 3} : Set G)
    change Nat.card {g : G // orderOf g = 3} + Nat.card {g : G // orderOf g ≠ 3} = Nat.card G at hadd
    have hsurj : Nat.card {g : G // orderOf g ≠ 3} ≤ Nat.card Q := by omega
    exact Or.inr (Or.inl ⟨Q, sylow_normal_of_card_orderOf_ne_le Nat.prime_three (by decide) Q hsurj, hQ⟩)

/-- info: 'Erdos1160.order_forty_eight_sylow_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_forty_eight_sylow_cases

end Erdos1160
