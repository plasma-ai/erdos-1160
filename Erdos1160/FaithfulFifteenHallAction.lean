module

public import Erdos1160.NormalPrime
public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.SemidirectExtensionSection
public import Mathlib.GroupTheory.Rank

import Erdos1160.OrderFifteenCyclic
import Erdos1160.OrderFiveOrbitCentralizer

/-!
# Faithful Hall actions of order fifteen

When the odd prime factors occur once, a kernel of the order-fifteen action
produces a normal subgroup of order three or five.
-/

@[expose] public section

open MulAction SemidirectProduct Subgroup

namespace Erdos1160

private theorem normal_prime_of_dvd_center_of_factorization_one {E : FiniteGrp.{0}}
    (W : Subgroup E) [W.Normal]
    {p : ℕ} [Fact p.Prime] (hp : (Nat.card E).factorization p = 1)
    (hz : p ∣ Nat.card (center W)) : HasNormalPrime p E := by
  let P : Sylow p (center W) := default
  have hPp := P.dvd_card_of_dvd_card hz
  have hPdiv : Nat.card P ∣ Nat.card E :=
    (P : Subgroup (center W)).card_subgroup_dvd_card.trans
      ((center W).card_subgroup_dvd_card.trans W.card_subgroup_dvd_card)
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  have hkLe : k ≤ 1 := by
    have h := ((Fact.out : p.Prime).pow_dvd_iff_le_factorization (Nat.card_pos.ne' : Nat.card E ≠ 0)).mp
      (hk ▸ hPdiv)
    rwa [hp] at h
  have hkNe : k ≠ 0 := by
    intro h
    have hone : Nat.card P = 1 := by rw [hk, h, pow_zero]
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (hone ▸ hPp))
  have hPcard : Nat.card P = p := by rw [hk, show k = 1 by omega, pow_one]
  let : (P : Subgroup (center W)).Characteristic := P.characteristic_of_normal inferInstance
  let L₀ := (P : Subgroup (center W)).map (center W).subtype
  let : L₀.Characteristic := inferInstance
  let L := L₀.map W.subtype
  have hL : Nat.card L = Nat.card P :=
    (Subgroup.card_map_of_injective W.subtype_injective).trans
      (Subgroup.card_map_of_injective (center W).subtype_injective)
  exact ⟨L, inferInstance, hL.trans hPcard⟩

/-- The lifted subgroup of order fifteen acts faithfully on the kernel
when the ambient group has no normal subgroup of order three or five. -/
theorem hall_fifteen_action_injective_of_factorization_one {N H T : Type} [Group N] [Group H] [Finite H] [Group T]
    {E : FiniteGrp.{0}} {φ : T →* MulAut H}
    (hH : Nat.card H = 15) (h₃ : (Nat.card E).factorization 3 = 1)
    (h₅ : (Nat.card E).factorization 5 = 1)
    (hthree : ¬ HasNormalPrime 3 E) (hfive : ¬ HasNormalPrime 5 E)
    (S : GroupExtension N E (H ⋊[φ] T)) (D : S.SemidirectSection) :
    Function.Injective (S.conjAct.comp D.normalLift) := by
  let U : Subgroup (H ⋊[φ] T) := (SemidirectProduct.inl : H →* H ⋊[φ] T).range
  let : U.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let W := U.comap S.rightHom
  let : W.Normal := Subgroup.normal_comap S.rightHom
  let α : H →* W := D.normalLift.codRestrict W fun h =>
    ⟨h, (D.normalLift_rightHom h).symm⟩
  have hα : Function.Injective α := by
    intro a b h
    apply SemidirectProduct.inl_injective (φ := φ)
    rw [← D.normalLift_rightHom a, ← D.normalLift_rightHom b]
    exact congrArg (fun (w : W) => S.rightHom (w : E)) h
  let f := S.conjAct.comp D.normalLift
  by_contra hf
  have hker : f.ker ≠ ⊥ := fun h => hf ((MonoidHom.ker_eq_bot_iff f).mp h)
  have hkerOne : Nat.card f.ker ≠ 1 := fun h => hker (f.ker.eq_bot_of_card_eq h)
  obtain ⟨p, hp, hpker⟩ := Nat.exists_prime_and_dvd hkerOne
  let : Fact p.Prime := ⟨hp⟩
  have hpFifteen : p ∣ 15 := hpker.trans (hH ▸ f.ker.card_subgroup_dvd_card)
  have hpCases : p = 3 ∨ p = 5 :=
    (hp.dvd_mul.mp (show p ∣ 3 * 5 from hpFifteen)).imp
      (fun h => ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one)
      (fun h => ((Nat.dvd_prime Nat.prime_five).mp h).resolve_left hp.ne_one)
  let C := f.ker.map α
  have hAb := isMulCommutative_of_card_fifteen hH
  have hCW : C ≤ center W := by
    rintro _ ⟨h, hh, rfl⟩
    apply mem_center_iff.mpr
    intro x
    have hx : S.rightHom (x : E) ∈ U := x.property
    obtain ⟨a, ha⟩ := hx
    have hxker : (x : E) * (D.normalLift a)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        D.normalLift_rightHom, ha, mul_inv_cancel]
    obtain ⟨n, hn⟩ := hxker
    have hx' : (x : E) = S.inl n * D.normalLift a := by
      rw [hn, inv_mul_cancel_right]
    have hAct : S.conjAct (D.normalLift h) = 1 := MonoidHom.mem_ker.mp hh
    have hncomm : Commute (D.normalLift h) (S.inl n) := by
      apply mul_inv_eq_iff_eq_mul.mp
      have hc := S.inl_conjAct_comm (e := D.normalLift h) (n := n)
      rw [hAct, MulAut.one_apply] at hc
      exact hc.symm
    have hha : Commute h a := hAb.is_comm.comm h a
    have hacomm : Commute (D.normalLift h) (D.normalLift a) := hha.map D.normalLift
    apply Subtype.ext
    change (x : E) * D.normalLift h = D.normalLift h * (x : E)
    rw [hx']
    exact (hncomm.mul_right hacomm).eq.symm
  have hCcard : Nat.card C = Nat.card f.ker := Subgroup.card_map_of_injective hα
  have hcenter : p ∣ Nat.card (center W) :=
    (hCcard.symm ▸ hpker).trans (Subgroup.card_dvd_of_le hCW)
  rcases hpCases with rfl | rfl
  · exact hthree (normal_prime_of_dvd_center_of_factorization_one W h₃ hcenter)
  · exact hfive (normal_prime_of_dvd_center_of_factorization_one W h₅ hcenter)

/-- A faithful order-fifteen action on a small binary group fixes at most
one sixteenth of that group. -/
theorem hall_fifteen_fixed_card_bound {N H : Type} [Group N] [Finite N] [Group H] [Finite H]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) (hn₄ : 4 ≤ n) (hn₇ : n ≤ 7)
    (hH : Nat.card H = 15) (f : H →* MulAut N) (hf : Function.Injective f) :
    16 * Nat.card {x : N // ∀ h : H, f h x = x} ≤ 2 ^ n := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  have hα : orderOf (f a) = 5 := (orderOf_injective f hf a).trans ha
  let ι (x : {x : N // ∀ h : H, f h x = x}) : {x : N // f a x = x} := ⟨x, x.property a⟩
  have hι : Function.Injective ι := fun _ _ h =>
    Subtype.ext (congrArg (fun y : {x : N // f a x = x} => (y : N)) h)
  have hbound := (Nat.card_le_card_of_injective ι hι).trans
    (card_fixed_order_five_mulAut_le_small_power hN hn₇ (f a) hα)
  exact (Nat.mul_le_mul_left 16 hbound).trans_eq (by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le hn₄])

/-- A faithful order-fifteen action on a binary kernel of order sixty-four
and rank at most four has a normalizer whose Sylow two-subgroups have order at most 512. -/
theorem card_normalizerSylowTwo_fifteen_le_512_of_rank_le_four
    {N : Type} [Group N] [Finite N] (hN : Nat.card N = 64) (hr : Group.rank N ≤ 4)
    (U : Subgroup (MulAut N)) (hU : Nat.card U = 15) : Nat.card (normalizerSylowTwo U) ≤ 512 := by
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsCyclic U := isCyclic_of_card_fifteen hU
  let : Finite (MulAut U) := Finite.of_injective (fun f : MulAut U => (f : U → U)) DFunLike.coe_injective
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := U) 5 (by rw [hU]; decide)
  have ha' : orderOf (a : MulAut N) = 5 := (Subgroup.orderOf_coe a).trans ha
  let W := normalizerSylowTwo U
  have hW : W ≤ Subgroup.normalizer (U : Set (MulAut N)) := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  let f : W →* MulAut U := U.normalizerMonoidHom.comp (Subgroup.inclusion hW)
  let C := Subgroup.centralizer ({(a : MulAut N)} : Set (MulAut N))
  let e (x : f.ker) : C := ⟨x.val.val, by
    have hx : Subgroup.inclusion hW x.val ∈ U.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp x.property)
    rw [Subgroup.normalizerMonoidHom_ker] at hx
    exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr a.property) hx⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : C => (y : MulAut N)) h))
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 6) hN
  have hC : Nat.card C ≤ 64 := by
    have h := card_centralizer_order_five_mulAut_le_power_rank hp (a : MulAut N) ha'
    rw [hN] at h
    exact h.trans (by simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < 64) (show Group.rank N - 4 + 1 ≤ 1 by omega)))
  have hUaut : Nat.card (MulAut U) = 8 := by rw [IsCyclic.card_mulAut, hU]; decide +kernel
  have hrange : Nat.card f.range ≤ 8 :=
    (Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective).trans_eq hUaut
  rw [← Subgroup.card_ker_mul_card_range f]
  exact (Nat.mul_le_mul ((Nat.card_le_card_of_injective e he).trans hC) hrange).trans_eq (by decide)

end Erdos1160

/-- info: 'Erdos1160.card_normalizerSylowTwo_fifteen_le_512_of_rank_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normalizerSylowTwo_fifteen_le_512_of_rank_le_four
