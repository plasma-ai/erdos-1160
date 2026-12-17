module

public import Erdos1160.EightAutomorphismOrder
public import Erdos1160.FrattiniSylowThree
public import Erdos1160.MixedAbelianEightAutomorphisms

import Erdos1160.OrderEightAutomorphismCount

/-!
# Three-actions on mixed Frattini kernels with index-four centralizer

The Sylow three action fixes the mixed Frattini group and acts trivially
on the centralizer quotient. Its restriction to the image of the
centralizer in the Frattini quotient is faithful.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem mulAut_sq_eq_one_of_fixed_subgroup {V : Type*} [Group V]
    (D : Subgroup V) (e : MulAut V)
    (hfix : ∀ d : D, e (d : V) = d) (hdiff : ∀ x : V, e x / x ∈ D)
    (hsquare : ∀ d : D, (d : V) ^ 2 = 1) : e ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  let d : D := ⟨e x / x, hdiff x⟩
  have hd : (d : V) * x = e x := div_mul_cancel _ _
  calc
    (e ^ 2) x = e (e x) := by rw [pow_two, MulAut.mul_apply]
    _ = e ((d : V) * x) := congrArg e hd.symm
    _ = (d : V) * ((d : V) * x) := by rw [map_mul, hfix d, hd.symm]
    _ = (1 : MulAut V) x := by rw [← mul_assoc, ← pow_two, hsquare d, one_mul, MulAut.one_apply]

private theorem mulAut_div_mem_centralizer_of_fixed {P : Type*} [Group P]
    (A : Subgroup P) [A.Normal] (e : MulAut P) (hfix : ∀ a : A, e (a : P) = a)
    (x : P) : e x / x ∈ centralizer (A : Set P) := by
  refine mem_centralizer_iff.mpr fun a ha => ?_
  let b := x⁻¹ * a * x
  have hb : b ∈ A := by
    simpa only [b, inv_inv] using (inferInstance : A.Normal).conj_mem a ha x⁻¹
  have hab : e x * b * (e x)⁻¹ = a := by
    calc
      _ = e (x * b * x⁻¹) := by simp only [map_mul, map_inv, hfix ⟨b, hb⟩]
      _ = e a := by simp [b, mul_assoc]
      _ = _ := hfix ⟨a, ha⟩
  calc
    a * (e x / x) = (e x * b * (e x)⁻¹) * e x * x⁻¹ := by
      rw [hab, div_eq_mul_inv, mul_assoc]
    _ = (e x / x) * a := by simp [b, div_eq_mul_inv, mul_assoc]

private def mulAutOfInvariantSubgroup {H V : Type*} [Group H] [Group V]
    (f : H →* MulAut V) (D : Subgroup V)
    (hD : ∀ a : H, D.map (f a).toMonoidHom = D) : H →* MulAut D where
  toFun a := ((f a).subgroupMap D).trans (MulEquiv.subgroupCongr (hD a))
  map_one' := by
    apply MulEquiv.ext
    intro d
    apply Subtype.ext
    change f 1 (d : V) = d
    rw [map_one, MulAut.one_apply]
  map_mul' a b := by
    apply MulEquiv.ext
    intro d
    apply Subtype.ext
    change f (a * b) (d : V) = f a (f b (d : V))
    rw [map_mul, MulAut.mul_apply]

/-- An index-four centralizer of the mixed Frattini subgroup in a rank-five
2-group bounds the Sylow three order of the automorphism group by three. -/
theorem card_sylow_three_mulAut_rank_five_mixed_index_four_le {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (hr : Group.rank P = 5)
    (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelEight))
    (hC : (centralizer (frattini P : Set P)).index = 4) (S : Sylow 3 (MulAut P)) :
    Nat.card S ≤ 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let A := frattini P
  let C := centralizer (A : Set P)
  let q := QuotientGroup.mk' A
  let D := C.map q
  obtain ⟨u⟩ := hK
  have hAC : A ≤ C := by
    intro a ha
    refine mem_centralizer_iff.mpr fun b hb => ?_
    have h : (⟨b, hb⟩ : A) * ⟨a, ha⟩ = ⟨a, ha⟩ * ⟨b, hb⟩ := by
      apply u.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg Subtype.val h
  have hcardA : Nat.card (MulAut A) = 8 :=
    (Nat.card_congr (MulAut.congr u).toEquiv).trans card_mulAut_cyclic_four_times_two
  have hfix (s : S) (a : A) : (s : MulAut P) (a : P) = a := by
    obtain ⟨j, hj⟩ := S.isPGroup' s
    let f := (MulAut.characteristic A).domRestrict S.toSubgroup
    have hpow : f s ^ 3 ^ j = 1 := by rw [← map_pow, hj, map_one]
    have hpow' : f s ^ 8 = 1 := hcardA ▸ pow_card_eq_one'
    have hone : f s = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 3 8).pow_left j)
        (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one hpow'))
    exact congrArg Subtype.val (DFunLike.congr_fun hone a)
  let F := (frattiniQuotientMulAut P).domRestrict S.toSubgroup
  have hD (s : S) : D.map (F s).toMonoidHom = D := by
    have hcomp : (F s).toMonoidHom.comp q = q.comp (s : MulAut P).toMonoidHom := by
      apply MonoidHom.ext
      intro x
      rfl
    change (C.map q).map (F s).toMonoidHom = C.map q
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
      Subgroup.characteristic_iff_map_eq.mp (inferInstance : C.Characteristic) (s : MulAut P)]
  let L := mulAutOfInvariantSubgroup F D hD
  obtain ⟨v⟩ := frattini_binary_coordinates hP
  have hsquare (d : D) : (d : P ⧸ A) ^ 2 = 1 := by
    apply v.injective
    rw [map_pow, map_one, pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    exact (by decide +kernel : ∀ z : ZMod 2, z + z = 0) ((v d.val).toAdd i)
  have hinj : Function.Injective L := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro s hs
    have hL : L s = 1 := MonoidHom.mem_ker.mp hs
    have hfixD (d : D) : F s (d : P ⧸ A) = d := congrArg Subtype.val (DFunLike.congr_fun hL d)
    have hdiff (y : P ⧸ A) : F s y / y ∈ D := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
      have hx := mulAut_div_mem_centralizer_of_fixed A (s : MulAut P) (hfix s) x
      have hx' := Subgroup.mem_map_of_mem q hx
      change q ((s : MulAut P) x) / q x ∈ D
      simpa only [map_div] using hx'
    have htwo := mulAut_sq_eq_one_of_fixed_subgroup D (F s) hfixD hdiff hsquare
    obtain ⟨j, hj⟩ := S.isPGroup' s
    have hthree : F s ^ 3 ^ j = 1 := by rw [← map_pow, hj, map_one]
    have hone : F s = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 3 2).pow_left j)
        (orderOf_dvd_of_pow_eq_one hthree) (orderOf_dvd_of_pow_eq_one htwo))
    exact frattiniQuotientMulAut_injective_on_sylow_three hP S (hone.trans F.map_one.symm)
  have hidx : D.index = 4 := by
    calc
      _ = Nat.card ((P ⧸ A) ⧸ D) := D.index_eq_card
      _ = Nat.card (P ⧸ C) := Nat.card_congr
        (QuotientGroup.quotientQuotientEquivQuotient A C hAC).toEquiv
      _ = _ := C.index_eq_card.symm.trans hC
  have hDcard : Nat.card D = 8 := by
    have hd := D.card_mul_index
    rw [hidx, card_frattini_quotient_two_pow_rank hP, hr] at hd
    omega
  have hdiv := Subgroup.card_dvd_of_injective L hinj
  obtain ⟨j, hj⟩ := S.isPGroup'.exists_card_eq
  have hjle : j ≤ 1 := by
    by_contra! hlarge
    have h9 : 9 ∣ Nat.card S := by
      rw [hj]
      exact pow_dvd_pow 3 (by omega : 2 ≤ j)
    exact (nine_not_dvd_card_mulAut_order_eight hDcard) (h9.trans hdiv)
  rw [hj]
  exact Nat.pow_le_pow_right (by decide) hjle

/--
info: 'Erdos1160.card_sylow_three_mulAut_rank_five_mixed_index_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_three_mulAut_rank_five_mixed_index_four_le

end Erdos1160
