module

public import Erdos1160.PrimePairMarkedCycle

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-! # Counting permutations that normalize the two-point stabilizer -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SeedFifteen.PrimePairRow

variable (r : PrimePairRow)

private theorem prime_cycle_centralizer (z : Perm r.Points) (hz : orderOf z = r.p) :
    Nat.card (Subgroup.centralizer ({z} : Set (Perm r.Points))) = r.p := by
  have hc : z.IsCycle := Perm.isCycle_of_prime_order'
    (hz.symm ▸ r.prime) (by rw [hz, Fintype.card_fin]; cases r <;> decide)
  have ht : z.cycleType = {r.p} := by rw [hc.cycleType, ← hc.orderOf, hz]
  rw [Perm.nat_card_centralizer, Fintype.card_fin, ht]
  cases r <;> decide

/-- A nonidentity permutation of order dividing the pair stabilizer order in the normalizer of
the prime cycle fixes only the two marked points. -/
private theorem fixed_points (z d : Perm r.Points)
    (hz : orderOf z = r.p) (hd : orderOf d ∣ r.h) (hd1 : d ≠ 1) {a b : r.Points} (hab : a ≠ b)
    (hza : z a = a) (hdb : d b = b)
    (hN : d ∈ Subgroup.normalizer (Subgroup.zpowers z : Set (Perm r.Points))) :
    ∀ x : r.Points, d x = x ↔ x = a ∨ x = b := by
  have hcycle : z.IsCycle := Perm.isCycle_of_prime_order'
    (hz.symm ▸ r.prime) (by rw [hz, Fintype.card_fin]; cases r <;> decide)
  have hsz : z.support.card = r.p := hcycle.orderOf.symm.trans hz
  have hcardz : Nat.card (Function.fixedPoints z) = 1 := by
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Perm.sum_cycleType, Fintype.card_fin, hsz]
    omega
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hcardz
  have hfixz (x : r.Points) (hx : z x = x) : x = a :=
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
  have hsupport : (z.support : Set r.Points) = {x | z x ≠ x} := by
    ext x
    exact Perm.mem_support
  have hcycleOn : z.IsCycleOn (z.support : Set r.Points) := hsupport.symm ▸ hcycle.isCycleOn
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
    have hcommute : d ∈ Subgroup.centralizer ({z ^ k} : Set (Perm r.Points)) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mp (hm.symm.trans heq))
    have hnontrivial : z ^ k ≠ 1 := by
      intro h1
      rw [h1, Perm.one_apply] at hk
      exact h.2 hk.symm
    let c : Subgroup.zpowers z := ⟨z ^ k, Subgroup.zpow_mem_zpowers z k⟩
    have horder : orderOf (z ^ k) = r.p := by
      have hcdiv : orderOf (z ^ k) ∣ r.p := by
        have hco : orderOf (z ^ k) = orderOf c := Subgroup.orderOf_coe c
        rw [hco]
        have hcdiv := _root_.orderOf_dvd_natCard c
        rwa [Nat.card_zpowers, hz] at hcdiv
      rcases (Nat.dvd_prime r.prime).mp hcdiv with hc1 | hc13
      · exact (hnontrivial (orderOf_eq_one_iff.mp hc1)).elim
      · exact hc13
    let D := Subgroup.centralizer ({z ^ k} : Set (Perm r.Points))
    have hD : Nat.card D = r.p :=
      r.prime_cycle_centralizer (z ^ k) horder
    let v : D := ⟨d, hcommute⟩
    have hv : orderOf v = orderOf d := (Subgroup.orderOf_coe v).symm
    have hdiv := orderOf_dvd_natCard v
    rw [hv, hD] at hdiv
    exact hd1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by cases r <;> decide : Nat.Coprime r.h r.p) hd hdiv))
  · rintro (rfl | rfl)
    · exact hda
    · exact hdb

/-- A subgroup of the prescribed order in the normalizer of the prime cycle fixing
a second point has a bounded normalizer. -/
theorem pair_normalizer_bound (D : Subgroup (Perm r.Points))
    [IsCyclic D]
    (z : Perm r.Points) (hz : orderOf z = r.p) {a b : r.Points} (hab : a ≠ b)
    (hza : z a = a) (hD : Nat.card D = r.h)
    (hnorm : D ≤ Subgroup.normalizer (Subgroup.zpowers z : Set (Perm r.Points)))
    (hfix : ∀ d ∈ D, d b = b) :
    Nat.card (Subgroup.normalizer (D : Set (Perm r.Points))) ≤ r.normalizerBudget := by
  obtain ⟨d₀, hd₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic D)
  let d : Perm r.Points := d₀
  have hd : orderOf d = r.h := (Subgroup.orderOf_coe d₀).trans (hd₀.trans hD)
  have hd_mem : d ∈ D := d₀.property
  have hd1 : d ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hd
    exact (show 1 ≠ r.h by cases r <;> decide) hd
  have hDgen : D = Subgroup.zpowers d := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hd_mem)
    rw [Nat.card_zpowers, hd, hD]
  have hfixed (u : Perm r.Points) (hu : u ∈ D) (hu1 : u ≠ 1) (x : r.Points) :
      u x = x ↔ x = a ∨ x = b :=
    r.fixed_points z u hz (hD ▸ D.orderOf_dvd_natCard hu) hu1 hab hza (hfix u hu) (hnorm hu) x
  have hpart (n : ℕ) (hn : n ∈ d.cycleType) : n = r.h := by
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
    have h₁ : n ∣ r.h := hd ▸ Perm.dvd_of_mem_cycleType hn
    have h₂ : r.h ∣ n := hd ▸ orderOf_dvd_iff_pow_eq_one.mpr hdn
    exact Nat.dvd_antisymm h₁ h₂
  have hs : d.support = ({a, b} : Finset r.Points)ᶜ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    exact not_congr (hfixed d hd_mem hd1 x)
  have hsupport : d.support.card = (r.p - 1) := by
    rw [hs, Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
    omega
  have hr : d.cycleType = Multiset.replicate d.cycleType.card r.h :=
    Multiset.eq_replicate_card.mpr hpart
  have hsum := d.sum_cycleType
  rw [hr, Multiset.sum_replicate, nsmul_eq_mul, hsupport] at hsum
  change d.cycleType.card * r.h = (r.p - 1) at hsum
  have hsize : d.cycleType.card = r.orbits := by
    unfold orbits
    rw [← hsum,Nat.mul_div_cancel _ r.h_pos]
  have htype : d.cycleType = Multiset.replicate r.orbits r.h := by simpa only [hsize] using hr
  have hcentralizer : Nat.card (Subgroup.centralizer ({d} : Set (Perm r.Points))) = r.centralizerOrder := by
    rw [Perm.nat_card_centralizer, Fintype.card_fin, htype]
    cases r <;> decide +kernel
  let f := D.normalizerMonoidHom
  have hker : Nat.card f.ker ≤ r.centralizerOrder := by
    change Nat.card D.normalizerMonoidHom.ker ≤ r.centralizerOrder
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer
        (D : Set (Perm r.Points)))).toEquiv]
    rw [hDgen, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure, hcentralizer]
  have hAut : Nat.card (MulAut D) = r.h.totient := by
    rw [IsCyclic.card_mulAut, hD]
  have hrange : Nat.card f.range ≤ r.h.totient := hAut ▸ f.range.card_le_card_group
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_le_mul hker hrange

end Erdos1160.SeedFifteen.PrimePairRow
