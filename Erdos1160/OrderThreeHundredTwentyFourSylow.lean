module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# The Sylow three action at order three hundred twenty-four

A nonnormal Sylow three subgroup is self-normalizing. The action on the four
Sylow three subgroups has image the alternating group and kernel of order twenty-seven.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Equiv

/-- At order three hundred twenty-four, a nonnormal Sylow three subgroup gives a quotient
isomorphic to the alternating group on four points, with kernel of order twenty-seven. -/
theorem order_three_hundred_twenty_four_of_nonnormal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 324) (P : Sylow 3 G) (hP : ¬ (P : Subgroup G).Normal) :
    ∃ π : G →* alternatingGroup (Fin 4), Function.Surjective π ∧ Nat.card π.ker = 27 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hPcard, hPindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 4) (k := 4) (by simpa using hG) (by decide)
  have hc : Nat.card (Sylow 3 G) = 4 := by
    have hd := P.card_dvd_index.trans (dvd_of_eq hPindex)
    have hm := card_sylow_modEq_one 3 G
    have hne : Nat.card (Sylow 3 G) ≠ 1 := fun h => hP (by
      let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact P.normal_of_subsingleton)
    have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
  let u := MulAction.toPermHom G (Sylow 3 G)
  let e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hNcard : Nat.card (Subgroup.normalizer (P : Set G)) = 81 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hN : Subgroup.normalizer (P : Set G) = (P : Subgroup G) := by
    symm
    apply Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
    change Nat.card (Subgroup.normalizer (P : Set G)) ≤ Nat.card (P : Subgroup G)
    exact (hNcard.trans hPcard.symm).le
  have hKP : f.ker ≤ (P : Subgroup G) := by
    rw [hker, ← hN]
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 3 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hKdiv : Nat.card f.ker ∣ 3 ^ 4 := hPcard ▸ Subgroup.card_dvd_of_le hKP
  have hKne : Nat.card f.ker ≠ 81 := by
    intro hK
    have heq := Subgroup.eq_of_le_of_card_ge hKP (hPcard.trans hK.symm).le
    exact hP (heq ▸ inferInstance)
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hfbound := Nat.le_of_dvd (by decide : 0 < 24)
    (hS ▸ f.range.card_subgroup_dvd_card)
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  have hK : Nat.card f.ker = 27 := by
    obtain ⟨a, ha, heq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hKdiv
    interval_cases a <;> norm_num at heq
    all_goals change Nat.card f.ker = _ at heq
    all_goals rw [heq] at hprod hKne ⊢
    all_goals omega
  rw [hK] at hprod
  have hindex := f.range.card_mul_index
  rw [hS, show Nat.card f.range = 12 by omega] at hindex
  have hAlt : f.range = alternatingGroup (Fin 4) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
  let j := MulEquiv.subgroupCongr hAlt
  let π := j.toMonoidHom.comp f.rangeRestrict
  have hπker : π.ker = f.ker := by
    ext x
    change j (f.rangeRestrict x) = 1 ↔ f x = 1
    rw [← j.map_one, j.injective.eq_iff]
    exact Subtype.ext_iff
  exact ⟨π, j.surjective.comp f.rangeRestrict_surjective, hπker ▸ hK⟩

/-- info: 'Erdos1160.order_three_hundred_twenty_four_of_nonnormal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_three_hundred_twenty_four_of_nonnormal_three

end Erdos1160
