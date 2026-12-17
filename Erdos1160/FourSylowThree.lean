module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Four Sylow three subgroups

If the Sylow three subgroups have prime order, their nontrivial conjugation
action has kernel of order coprime to three. With four Sylow three subgroups
and odd part three, the image contains twelve or twenty-four permutations.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- The conjugation action on more than one Sylow subgroup of prime order
has kernel of order indivisible by that prime. -/
theorem not_dvd_card_sylow_action_ker_of_card_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hcount : 1 < Nat.card (Sylow p G)) :
    ¬ p ∣ Nat.card (MulAction.toPermHom G (Sylow p G)).ker := by
  classical
  let f := MulAction.toPermHom G (Sylow p G)
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) p hd
  let R : Subgroup G := Subgroup.zpowers (x : G)
  have hR : Nat.card R = p := (Nat.card_zpowers (x : G)).trans ((Subgroup.orderOf_coe x).trans hx)
  have hRp : IsPGroup p R := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hR)
  have hle (P : Sylow p G) : f.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow p G) => v P) (MonoidHom.mem_ker.mp hg)
  have hRle (P : Sylow p G) : R ≤ P := by
    have hnorm : R ≤ Subgroup.normalizer (P : Set G) :=
      (Subgroup.zpowers_le.mpr x.property).trans (hle P)
    have hi := hRp.inf_normalizer_sylow P
    rwa [inf_eq_left.mpr hnorm, eq_comm, inf_eq_left] at hi
  have heq (P : Sylow p G) : R = P :=
    Subgroup.eq_of_le_of_card_ge (hRle P) ((hP P).trans hR.symm).le
  let : Subsingleton (Sylow p G) := ⟨fun P Q => Sylow.ext ((heq P).symm.trans (heq Q))⟩
  exact (not_le_of_gt hcount) (Finite.card_le_one_iff_subsingleton.mpr inferInstance)

/-- When the odd part is three and there are four Sylow three subgroups, there
is a normal Sylow two subgroup or a symmetric quotient of order twenty-four. -/
theorem odd_part_three_of_four_sylows {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]
    {a : ℕ} (hG : Nat.card G = 3 * 2 ^ a) (hc : Nat.card (Sylow 3 G) = 4) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 2 ^ a) ∨
      ∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker * 24 = 3 * 2 ^ a := by
  classical
  let u := MulAction.toPermHom G (Sylow 3 G)
  let e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin (Sylow 3 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hP (P : Sylow 3 G) : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) (hG.trans (mul_comm _ _))).1
  have hnot : ¬ 3 ∣ Nat.card f.ker := by
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [hc]; decide)
  have hprod := Subgroup.card_ker_mul_card_range f
  have hthree : 3 ∣ Nat.card f.range := by
    have hd : 3 ∣ Nat.card G := hG ▸ Nat.dvd_mul_right _ _
    rw [← hprod] at hd
    exact (Nat.prime_three.dvd_mul.mp hd).resolve_left hnot
  let P : Sylow 3 G := Classical.choice inferInstance
  have hle : f.ker ≤ Subgroup.normalizer (P : Set G) := by
    rw [hker]
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 3 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hfour : 4 ∣ Nat.card f.range := by
    have hh := Subgroup.index_dvd_of_le hle
    have hind : (Subgroup.normalizer (P : Set G)).index = 4 := P.card_eq_index_normalizer.symm.trans hc
    rwa [hind, Subgroup.index_ker f] at hh
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hb : Nat.card f.range ≤ 24 := Nat.le_of_dvd (by decide) (hS ▸ f.range.card_subgroup_dvd_card)
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have hdiv := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd hthree hfour
  obtain ⟨k, hk⟩ := hdiv
  have hcases : Nat.card f.range = 12 ∨ Nat.card f.range = 24 := by omega
  rcases hcases with h | h
  · have hindex := f.range.card_mul_index
    rw [h, hS] at hindex
    have hAlt : f.range = alternatingGroup (Fin 4) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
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
  · have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (h.trans hS.symm)
    rw [h, hG] at hprod
    exact Or.inr ⟨f, MonoidHom.range_eq_top.mp htop, hprod⟩

/-- info: 'Erdos1160.odd_part_three_of_four_sylows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odd_part_three_of_four_sylows

end Erdos1160
