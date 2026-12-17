module

public import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.PointwiseFrattiniRotationCentralizer

/-!
# The reflection count when the rotation fixes the Frattini subgroup

The Frattini quotient has one fixed dimension. An inverter therefore
has only one fixed lift coordinate in the Frattini kernel.
-/

@[expose] public section

namespace Erdos1160

/-- For a rank-five kernel of order 256, an order-three automorphism fixing
sixteen elements and the Frattini subgroup pointwise has at most 240
involutive Frattini inverters. -/
theorem card_order256_rank_five_sixteen_fixed_inverters_of_pointwise_frattini_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16)
    (hpoint : ∀ x : frattini N, a (x : N) = (x : N)) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 240 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hΦ : Nat.card (frattini N) = 8 := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at h
    omega
  have hΦfixed : Nat.card {x : frattini N // a (x : N) = (x : N)} = 8 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv hpoint)).trans hΦ
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hΦfixed, hfcpow] at hprod
  change 16 = 8 * 2 ^ d at hprod
  have hdpow : (2 : ℕ) ^ d = 2 := by omega
  have hd : d = 1 := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hdpow
  have hdim : Module.finrank (ZMod 2) V = 5 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr]
  have hm : Module.finrank (ZMod 2) (ternaryMoving α) = 4 := by
    have h := (ternaryFixed_finrank_add_moving α hα).trans hdim
    change d + Module.finrank (ZMod 2) (ternaryMoving α) = 5 at h
    omega
  have hK := card_frattini_kernel_centralizer_le_of_pointwise hp a ha e hpoint
  change Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
    Nat.card (frattini N) ^ d at hK
  rw [hΦ, hd] at hK
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  have hI := card_binary_inverters_le_thirty_of_moving_finrank α hα hd.le hm
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  exact hb.trans (Nat.mul_le_mul hI hK)

end Erdos1160

/-- info: 'Erdos1160.card_order256_rank_five_sixteen_fixed_inverters_of_pointwise_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order256_rank_five_sixteen_fixed_inverters_of_pointwise_frattini_le
