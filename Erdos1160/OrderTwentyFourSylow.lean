module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# The Sylow three action at order twenty-four

The action on four Sylow three subgroups has image of order twelve or
twenty-four. In the first case the preimage of the Klein four subgroup of
the alternating group is a normal Sylow two subgroup.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- If a Sylow three subgroup of a group of order twenty-four is nonnormal,
then there is a normal subgroup of order eight or the group is symmetric. -/
theorem order_twenty_four_of_nonnormal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 24) [Fact (Nat.Prime 3)] (P : Sylow 3 G)
    (hP : ¬ (P : Subgroup G).Normal) :
    (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 8) ∨ Nonempty (G ≃* Perm (Fin 4)) := by
  classical
  have hPindex : P.index = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 8) (by simpa using hG) (by decide)).2
  have hd := P.card_dvd_index.trans (dvd_of_eq hPindex)
  have hm := card_sylow_modEq_one 3 G
  have hp := Nat.card_pos (α := Sylow 3 G)
  have hc : Nat.card (Sylow 3 G) = 4 := by
    have hne : Nat.card (Sylow 3 G) ≠ 1 := fun h => hP (by
      let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.1 h.le
      exact Sylow.normal_of_subsingleton P)
    have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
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
      have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 8) (by simpa using hG) (by decide)).1
      simpa only [pow_one, hRcard] using hQ.le)
    let : Subsingleton (Sylow 3 G) := ⟨fun Q Q' => Sylow.ext ((hR_eq Q).symm.trans (hR_eq Q'))⟩
    have hb := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 G))
    omega
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 6 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKdvd : Nat.card f.ker ∣ 6 := by
    rw [hker, ← hNcard]
    exact Subgroup.card_dvd_of_le (hker_le P)
  rw [← hker] at hnot
  have hK : Nat.card f.ker = 1 ∨ Nat.card f.ker = 2 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 6) hKdvd
    interval_cases h : Nat.card f.ker
    all_goals norm_num [h] at *
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  rcases hK with hK | hK
  · rw [hK, one_mul] at hprod
    have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (hprod.trans hS.symm)
    have hf : Function.Bijective f := ⟨(MonoidHom.ker_eq_bot_iff f).1 (f.ker.eq_bot_of_card_eq hK),
      (MonoidHom.range_eq_top (f := f)).1 htop⟩
    exact Or.inr ⟨MulEquiv.ofBijective f hf⟩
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

/-- info: 'Erdos1160.order_twenty_four_of_nonnormal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_twenty_four_of_nonnormal_three

end Erdos1160
