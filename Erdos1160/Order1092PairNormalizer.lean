module

public import Mathlib.GroupTheory.Perm.Centralizer

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-!
# The two-point stabilizer normalizer at order 1092

The two six-cycles have centralizer of order 144. Their cyclic group
has at most two automorphisms.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem card_centralizer_thirteen_cycle (z : Perm (Fin 14)) (hz : orderOf z = 13) :
    Nat.card (Subgroup.centralizer ({z} : Set (Perm (Fin 14)))) = 13 := by
  have hc : z.IsCycle := Perm.isCycle_of_prime_order'
    (hz.symm ▸ (by decide : Nat.Prime 13)) (by rw [hz, Fintype.card_fin]; decide)
  have ht : z.cycleType = {13} := by rw [hc.cycleType, ← hc.orderOf, hz]
  rw [Perm.nat_card_centralizer, Fintype.card_fin, ht]
  decide

/-- A nonidentity permutation of order dividing six in the normalizer of
a thirteen-cycle fixes only the two marked points. -/
private theorem order1092_fixed_points (z d : Perm (Fin 14))
    (hz : orderOf z = 13) (hd : orderOf d ∣ 6) (hd1 : d ≠ 1) {a b : Fin 14} (hab : a ≠ b)
    (hza : z a = a) (hdb : d b = b)
    (hN : d ∈ Subgroup.normalizer (Subgroup.zpowers z : Set (Perm (Fin 14)))) :
    ∀ x : Fin 14, d x = x ↔ x = a ∨ x = b := by
  have hcycle : z.IsCycle := Perm.isCycle_of_prime_order'
    (hz.symm ▸ (by decide : Nat.Prime 13)) (by rw [hz, Fintype.card_fin]; decide)
  have hsz : z.support.card = 13 := hcycle.orderOf.symm.trans hz
  have hcardz : Nat.card (Function.fixedPoints z) = 1 := by
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Perm.sum_cycleType, Fintype.card_fin, hsz]
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hcardz
  have hfixz (x : Fin 14) (hx : z x = x) : x = a :=
    congrArg Subtype.val ((hu ⟨x, hx⟩).trans (hu ⟨a, hza⟩).symm)
  have hda : d a = a := by
    have hc : d⁻¹ * z * d ∈ Subgroup.zpowers z :=
      (Subgroup.mem_normalizer_iff''.mp hN z).mp (Subgroup.mem_zpowers z)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hc
    have he : (d⁻¹ * z * d) a = a := by
      rw [← hk]
      exact Perm.zpow_apply_eq_self_of_apply_eq_self hza k
    change d.symm (z (d a)) = a at he
    exact hfixz _ (d.symm_apply_eq.mp he)
  have hnotzb : z b ≠ b := fun hb => hab (hfixz b hb).symm
  have hbSupport : b ∈ z.support := Perm.mem_support.mpr hnotzb
  have hsupport : (z.support : Set (Fin 14)) = {x | z x ≠ x} := by
    ext x
    exact Perm.mem_support
  have hcycleOn : z.IsCycleOn (z.support : Set (Fin 14)) := hsupport.symm ▸ hcycle.isCycleOn
  intro x
  constructor
  · intro hx
    by_contra! h
    have hxz : z x ≠ x := fun hzx => h.1 (hfixz x hzx)
    obtain ⟨k, hk⟩ := hcycle.exists_zpow_eq hnotzb hxz
    have hc : d * z ^ k * d⁻¹ ∈ Subgroup.zpowers z :=
      (Subgroup.mem_normalizer_iff.mp hN (z ^ k)).mp (Subgroup.zpow_mem_zpowers z k)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hc
    have hdib : d.symm b = b := d.symm_apply_eq.mpr hdb.symm
    have hvalue : (z ^ m) b = (z ^ k) b := by
      rw [hm, Perm.mul_apply, Perm.mul_apply, show d⁻¹ b = b from hdib, hk]
      exact hx
    have heq : z ^ m = z ^ k := by
      apply zpow_eq_zpow_iff_modEq.mpr
      have he := (hcycleOn.zpow_apply_eq_zpow_apply hbSupport).mp hvalue
      simpa only [hsz, hz] using he
    have hcommute : d ∈ Subgroup.centralizer ({z ^ k} : Set (Perm (Fin 14))) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mp (hm.symm.trans heq))
    have hnontrivial : z ^ k ≠ 1 := by
      intro h1
      rw [h1, Perm.one_apply] at hk
      exact h.2 hk.symm
    let c : Subgroup.zpowers z := ⟨z ^ k, Subgroup.zpow_mem_zpowers z k⟩
    have horder : orderOf (z ^ k) = 13 := by
      have hcdiv : orderOf (z ^ k) ∣ 13 := by
        have hco : orderOf (z ^ k) = orderOf c := Subgroup.orderOf_coe c
        rw [hco]
        have hcdiv := _root_.orderOf_dvd_natCard c
        rwa [Nat.card_zpowers, hz] at hcdiv
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hcdiv with hc1 | hc13
      · exact (hnontrivial (orderOf_eq_one_iff.mp hc1)).elim
      · exact hc13
    let D := Subgroup.centralizer ({z ^ k} : Set (Perm (Fin 14)))
    have hD : Nat.card D = 13 :=
      card_centralizer_thirteen_cycle (z ^ k) horder
    let v : D := ⟨d, hcommute⟩
    have hv : orderOf v = orderOf d := (Subgroup.orderOf_coe v).symm
    have hdiv := orderOf_dvd_natCard v
    rw [hv, hD] at hdiv
    exact hd1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 6 13) hd hdiv))
  · rintro (rfl | rfl)
    · exact hda
    · exact hdb

/-- A subgroup of order six in the normalizer of a thirteen-cycle fixing
a second point has normalizer order at most 288. -/
theorem card_normalizer_order_six_of_swap_pair_le (D : Subgroup (Perm (Fin 14)))
    [IsCyclic D]
    (z : Perm (Fin 14)) (hz : orderOf z = 13) {a b : Fin 14} (hab : a ≠ b)
    (hza : z a = a) (hD : Nat.card D = 6)
    (hnorm : D ≤ Subgroup.normalizer (Subgroup.zpowers z : Set (Perm (Fin 14))))
    (hfix : ∀ d ∈ D, d b = b) :
    Nat.card (Subgroup.normalizer (D : Set (Perm (Fin 14)))) ≤ 288 := by
  obtain ⟨d₀, hd₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic D)
  let d : Perm (Fin 14) := d₀
  have hd : orderOf d = 6 := (Subgroup.orderOf_coe d₀).trans (hd₀.trans hD)
  have hd_mem : d ∈ D := d₀.property
  have hd1 : d ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hd
    omega
  have hDgen : D = Subgroup.zpowers d := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hd_mem)
    rw [Nat.card_zpowers, hd, hD]
  have hfixed (u : Perm (Fin 14)) (hu : u ∈ D) (hu1 : u ≠ 1) (x : Fin 14) :
      u x = x ↔ x = a ∨ x = b :=
    order1092_fixed_points z u hz (hD ▸ D.orderOf_dvd_natCard hu) hu1 hab hza (hfix u hu) (hnorm hu) x
  have hpart (n : ℕ) (hn : n ∈ d.cycleType) : n = 6 := by
    obtain ⟨c, t, hdt, hdis, hcy, hcard⟩ := Perm.mem_cycleType_iff.mp hn
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcy.two_le_card_support)
    have hcx : c x ≠ x := Perm.mem_support.mp hx
    have htx : t x = x := (hdis x).resolve_left hcx
    have hdx : d x ≠ x := by
      intro he
      rw [hdt] at he
      exact hcx (hdis.mul_apply_eq_iff.mp he).1
    have hcn : orderOf c = n := hcy.orderOf.trans hcard
    have hdxn : (d ^ n) x = x := by
      rw [hdt, hdis.commute.mul_pow, Perm.mul_apply, Perm.pow_apply_eq_self_of_apply_eq_self htx n,
        ← hcn, pow_orderOf_eq_one, Perm.one_apply]
    have hdn : d ^ n = 1 := by
      by_contra hdn
      have he := (hfixed (d ^ n) (D.pow_mem hd_mem n) hdn x).mp hdxn
      exact hdx ((hfixed d hd_mem hd1 x).mpr he)
    have h₁ : n ∣ 6 := hd ▸ Perm.dvd_of_mem_cycleType hn
    have h₂ : 6 ∣ n := hd ▸ orderOf_dvd_iff_pow_eq_one.mpr hdn
    exact Nat.dvd_antisymm h₁ h₂
  have hs : d.support = ({a, b} : Finset (Fin 14))ᶜ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    exact not_congr (hfixed d hd_mem hd1 x)
  have hsupport : d.support.card = 12 := by
    rw [hs, Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
  have hr : d.cycleType = Multiset.replicate d.cycleType.card 6 :=
    Multiset.eq_replicate_card.mpr hpart
  have hsum := d.sum_cycleType
  rw [hr, Multiset.sum_replicate, nsmul_eq_mul, hsupport] at hsum
  change d.cycleType.card * 6 = 12 at hsum
  have hsize : d.cycleType.card = 2 := by omega
  have htype : d.cycleType = Multiset.replicate 2 6 := by simpa only [hsize] using hr
  have hcentralizer : Nat.card (Subgroup.centralizer ({d} : Set (Perm (Fin 14)))) = 144 := by
    rw [Perm.nat_card_centralizer, Fintype.card_fin, htype]
    norm_num [Multiset.replicate_succ, Nat.factorial]
  let f := D.normalizerMonoidHom
  have hker : Nat.card f.ker ≤ 144 := by
    change Nat.card D.normalizerMonoidHom.ker ≤ 144
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer
        (D : Set (Perm (Fin 14))))).toEquiv]
    rw [hDgen, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure, hcentralizer]
  have hAut : Nat.card (MulAut D) = 2 := by
    rw [IsCyclic.card_mulAut, hD]
    decide
  have hrange : Nat.card f.range ≤ 2 := hAut ▸ f.range.card_le_card_group
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_le_mul hker hrange

end Erdos1160

/--
info: 'Erdos1160.card_normalizer_order_six_of_swap_pair_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normalizer_order_six_of_swap_pair_le
