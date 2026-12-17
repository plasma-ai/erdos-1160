module

public import Erdos1160.AbelianExtensionTransfer
public import Mathlib.GroupTheory.Sylow

/-!
# Splitting over a Sylow subgroup of order three that acts trivially

The Frattini argument makes the normalizer realize every action on the kernel.
Cubing a lift of a generator then gives an invariant cyclic subgroup of the kernel.
-/

@[expose] public section

namespace Erdos1160

/-- An abelian exponent-three kernel with no invariant subgroup of order three
splits over a Sylow subgroup of order three when that subgroup acts trivially. -/
theorem nonempty_splitting_restrict_of_trivial_sylow_three_action
    {N E Q : Type*} [CommGroup N] [Group E] [Group Q] [Finite Q]
    [Fact (Nat.Prime 3)] (S : GroupExtension N E Q) (R : Sylow 3 Q)
    (hR : Nat.card R = 3) (hexp : ∀ n : N, n ^ 3 = 1)
    (htriv : ∀ r ∈ R.toSubgroup, S.quotientAction r = 1)
    (hNoLine : ∀ L : Subgroup N, (∀ q : Q, ∀ n ∈ L, S.quotientAction q n ∈ L) →
      Nat.card L ≠ 3) :
    Nonempty (S.restrict R.toSubgroup).Splitting := by
  classical
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [hR])
  have hrOrder : orderOf (r : Q) = 3 := (Subgroup.orderOf_coe r).trans hr
  have hrPow : (r : Q) ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hrOrder.dvd
  have hrGen : Subgroup.zpowers (r : Q) = R.toSubgroup := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr r.property)
    rw [Nat.card_zpowers, hrOrder, hR]
  obtain ⟨z, hz⟩ := S.rightHom_surjective (r : Q)
  have hzAction : S.conjAct z = 1 := by
    rw [← S.quotientAction_apply, hz]
    exact htriv r r.property
  have hzCommute (n : N) : Commute z (S.inl n) := by
    have h := S.inl_conjAct_comm (e := z) (n := n)
    rw [hzAction, MulAut.one_apply] at h
    exact (eq_mul_inv_iff_mul_eq.mp h).symm
  have hzCube : z ^ 3 ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hz, hrPow]
  obtain ⟨d, hd⟩ := hzCube
  have htop : Subgroup.normalizer (R.toSubgroup : Set Q) ⊔ S.quotientAction.ker = ⊤ :=
    R.normalizer_sup_eq_top' fun r hr => MonoidHom.mem_ker.mpr (htriv r hr)
  let L := Subgroup.zpowers d
  have hstable (q : Q) (n : N) (hn : n ∈ L) : S.quotientAction q n ∈ L := by
    have hq : q ∈ Subgroup.normalizer (R.toSubgroup : Set Q) ⊔ S.quotientAction.ker :=
      htop.symm ▸ Subgroup.mem_top q
    obtain ⟨y, hy, k, hk, hq⟩ := Subgroup.mem_sup_of_normal_right.mp hq
    have hyAction : S.quotientAction q = S.quotientAction y := by
      rw [← hq, map_mul, MonoidHom.mem_ker.mp hk, mul_one]
    obtain ⟨x, hx⟩ := S.rightHom_surjective y
    let w := x * z * x⁻¹
    have hwπ : S.rightHom w ∈ R.toSubgroup := by
      dsimp only [w]
      rw [map_mul, map_mul, map_inv, hx, hz]
      exact (Subgroup.mem_normalizer_iff.mp hy (r : Q)).mp r.property
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hrGen.symm ▸ hwπ)
    have hwMatch : S.rightHom w = S.rightHom (z ^ m) := by
      rw [map_zpow, hz, hm]
    have hwDifference : w * (z ^ m)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hwMatch,
        mul_inv_cancel]
    obtain ⟨a, ha⟩ := hwDifference
    have hw : w = S.inl a * z ^ m := by rw [ha, inv_mul_cancel_right]
    have hpowers : (z ^ m) ^ (3 : ℕ) = (z ^ (3 : ℕ)) ^ m := by
      have hint : (z ^ m) ^ (↑(3 : ℕ) : ℤ) = (z ^ (↑(3 : ℕ) : ℤ)) ^ m := by
        simp only [← zpow_mul, mul_comm m]
      simpa only [zpow_natCast] using hint
    have hCubeConj : w ^ 3 = (z ^ (3 : ℕ)) ^ m := by
      rw [hw, ((hzCommute a).symm.zpow_right m).mul_pow, ← map_pow, hexp, map_one,
        one_mul, hpowers]
    have hdAction : S.quotientAction q d = d ^ m := by
      apply S.inl_injective
      rw [hyAction, ← hx, S.quotientAction_apply, S.inl_conjAct_comm, hd, map_zpow]
      calc
        _ = w ^ 3 := by
          change (MulAut.conj x) (z ^ 3) = ((MulAut.conj x) z) ^ 3
          exact map_pow (MulAut.conj x) z 3
        _ = _ := hCubeConj.trans (congrArg (· ^ m) hd.symm)
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    rw [map_zpow, hdAction]
    exact L.zpow_mem (Subgroup.zpow_mem_zpowers d m) i
  have hdOne : d = 1 := by
    by_contra hdNe
    exact hNoLine L hstable ((Nat.card_zpowers d).trans (orderOf_eq_prime (hexp d) hdNe))
  have hzPow : z ^ 3 = 1 := by rw [← hd, hdOne, map_one]
  have hzNe : z ≠ 1 := by
    intro hzOne
    have hrOne : (r : Q) = 1 := by rw [← hz, hzOne, map_one]
    rw [hrOne, orderOf_one] at hrOrder
    contradiction
  let C := Subgroup.zpowers z
  have hCMap : C.map S.rightHom = R.toSubgroup := by
    rw [show C = Subgroup.zpowers z from rfl, MonoidHom.map_zpowers, hz, hrGen]
  have hCLe : C ≤ R.toSubgroup.comap S.rightHom := Subgroup.map_le_iff_le_comap.mp hCMap.le
  let f : C →* R.toSubgroup :=
    (S.rightHom.comp C.subtype).codRestrict R.toSubgroup fun c => hCLe c.property
  have hf : Function.Surjective f := by
    intro q
    have hq : (q : Q) ∈ C.map S.rightHom := hCMap.symm ▸ q.property
    obtain ⟨c, hc, he⟩ := Subgroup.mem_map.mp hq
    exact ⟨⟨c, hc⟩, Subtype.ext he⟩
  have hCard : Nat.card C = Nat.card R.toSubgroup :=
    ((Nat.card_zpowers z).trans (orderOf_eq_prime hzPow hzNe)).trans hR.symm
  let : Finite C := Nat.finite_of_card_ne_zero ((hCard.trans hR).trans_ne (by decide))
  let e := MulEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, hCard⟩)
  refine ⟨⟨(Subgroup.inclusion hCLe).comp e.symm.toMonoidHom, ?_⟩⟩
  intro q
  change f (e.symm q) = q
  exact e.apply_symm_apply q

end Erdos1160

/--
info: 'Erdos1160.nonempty_splitting_restrict_of_trivial_sylow_three_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonempty_splitting_restrict_of_trivial_sylow_three_action
