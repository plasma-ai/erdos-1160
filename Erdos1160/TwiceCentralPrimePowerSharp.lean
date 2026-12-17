module

public import Erdos1160.TwiceCentralPrimePowerOrder
public import Erdos1160.NilpotentProductCount

import all Erdos1160.TwiceCentralPrimePowerOrder
import all Erdos1160.OrderOneHundredEightNormalBound
import all Erdos1160.OrderTwoHundredSixteenNormal
import Erdos1160.CharacteristicAutomorphismKernel
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Sylow factors of twice-odd kernels
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem card_sylow_two_prime_automorphism_squares_le {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} (hp : p.Prime) (hQ : Nat.card Q = p) (S : Sylow 2 (MulAut Q)) :
    Nat.card {a : S // a ^ 2 = 1} ≤ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  let : Fact (Nat.card Q).Prime := ⟨hQ.symm ▸ hp⟩
  let U := (ZMod (Nat.card Q))ˣ
  let e := IsCyclic.mulAutMulEquiv Q
  let f : S →* U := e.toMonoidHom.comp S.toSubgroup.subtype
  refine (card_square_one_le_of_injective f (e.injective.comp Subtype.val_injective)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le (α := U) (by decide)

private theorem card_sylow_two_product_automorphism_squares_le {K : Type} [Group K] [Finite K]
    [Group.IsNilpotent K] {p q a B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (hodd : Odd q) (hK : Nat.card K = p * q ^ a)
    (hB : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q = q ^ a →
      ∀ S : Sylow 2 (MulAut Q), Nat.card {s : S // s ^ 2 = 1} ≤ B)
    (S : Sylow 2 (MulAut K)) :
    Nat.card {s : S // s ^ 2 = 1} ≤ 2 * B := by
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow q K := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (by rw [hK, mul_comm]) hqp
  let : Unique (Sylow q K) := Sylow.unique_of_normal P inferInstance
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  obtain ⟨A, C, f, hf⟩ := exists_sylow_two_mulAut_embedding (P : Subgroup K)
    (hP ▸ hodd.pow) S
  have hA := hB P hP A
  have hC := card_sylow_two_prime_automorphism_squares_le hp
    (P.index_eq_card.symm.trans hi) C
  let : Finite (MulAut (P : Subgroup K)) := Finite.of_injective
    (fun g : MulAut (P : Subgroup K) => (g : P → P)) DFunLike.coe_injective
  let : Finite (MulAut (K ⧸ (P : Subgroup K))) := Finite.of_injective
    (fun g : MulAut (K ⧸ (P : Subgroup K)) => (g : (K ⧸ (P : Subgroup K)) → _))
    DFunLike.coe_injective
  let code (s : {x : S // x ^ 2 = 1}) : {x : A // x ^ 2 = 1} × {y : C // y ^ 2 = 1} :=
    let hs : (f s.val) ^ 2 = 1 := by rw [← map_pow, s.property, map_one]
    (⟨(f s.val).1, congrArg Prod.fst hs⟩, ⟨(f s.val).2, congrArg Prod.snd hs⟩)
  have hinj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    apply hf
    exact Prod.ext (congrArg (fun u => u.1.val) h) (congrArg (fun u => u.2.val) h)
  calc
    _ ≤ Nat.card ({x : A // x ^ 2 = 1} × {y : C // y ^ 2 = 1}) :=
      Nat.card_le_card_of_injective code hinj
    _ ≤ B * 2 := by rw [Nat.card_prod]; exact Nat.mul_le_mul hA hC
    _ = _ := mul_comm _ _

/-- Count groups of twice a prime times a prime power using the square-one
automorphisms of each characteristic Sylow factor of the odd kernel. -/
theorem g_two_mul_central_prime_power_le_of_sylow_squares {p q a B : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (ha : 0 < a) (hoddq : Odd q)
    (hcount : ∀ d : Fin (q ^ a + 1), d.val ∣ q ^ a → d.val ≡ 1 [MOD p] → d.val = 1)
    (hact : (p * q ^ a).Coprime (p - 1)) (hodd : Odd (p * q ^ a))
    (hB : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q = q ^ a →
      ∀ S : Sylow 2 (MulAut Q), Nat.card {s : S // s ^ 2 = 1} ≤ B) :
    g (2 * (p * q ^ a)) ≤ (2 * B) * g (q ^ a) := by
  let k := p * q ^ a
  have hpq := (Nat.coprime_primes hp hq).mpr hne
  have hcop := hpq.pow_right a
  have hqp : ¬ q ∣ p := hq.coprime_iff_not_dvd.mp hpq.symm
  let : NeZero k := ⟨Nat.mul_ne_zero hp.ne_zero (pow_ne_zero _ hq.ne_zero)⟩
  have hcount' (d : ℕ) (hd : d ∣ q ^ a) (hm : d ≡ 1 [MOD p]) : d = 1 :=
    hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (pow_pos hq.pos _) hd)⟩ hd hm
  have hnil (K : FiniteGrp.{0}) (hK : Nat.card K = k) : Group.IsNilpotent K :=
    isNilpotent_of_central_prime_factor hp hq hcop hcount' hact hK
  let K₀ := FiniteGrp.of (CyclicPrime k)
  have hK₀ : Nat.card K₀ = k := by
    change Nat.card (CyclicPrime k) = k
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsets : {K : FiniteGrp.{0} | Nat.card K = k ∧ Group.IsNilpotent K} =
      {K : FiniteGrp.{0} | Nat.card K = k} := by
    ext K
    exact ⟨And.left, fun h => ⟨h, hnil K h⟩⟩
  have hg : g k = gWith (fun K => Group.IsNilpotent K) k := by
    rw [g, gWith, hsets]
  have hsplit := g_two_mul_odd_le_of_sylow_with_exception (B := 2 * B) (E := 0)
    hodd.not_two_dvd_nat K₀ hK₀ (fun K hK => by
      let : Group.IsNilpotent K := hnil K hK
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := default
      have hS := card_sylow_two_product_automorphism_squares_le hp hq hqp hoddq hK hB S
      exact ⟨S, hS, fun _ => hS⟩)
  rw [add_zero, hg] at hsplit
  have hk : k.primeFactors = {p, q} := by
    rw [hcop.primeFactors_mul, hp.primeFactors, Nat.primeFactors_prime_pow ha.ne' hq]
    exact singleton_union p {q}
  have hf₁ : k.factorization p = 1 := by
    rw [Nat.factorization_mul_apply_of_coprime hcop, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop), add_zero]
  have hf₂ : k.factorization q = a := by
    rw [Nat.factorization_mul_apply_of_coprime hcop, Nat.factorization_eq_zero_of_not_dvd hqp,
      Nat.factorization_pow_self hq, zero_add]
  have hgk := gWith_nilpotent_le_sylow_product k
  rw [hk, prod_insert (by simpa only [mem_singleton] using hne), prod_singleton,
    hf₁, hf₂, pow_one, g_prime hp, one_mul] at hgk
  exact hsplit.trans (Nat.mul_le_mul_left _ hgk)

/-- At most 120 isomorphism classes have order 270. -/
theorem g_two_hundred_seventy_le_120 : g 270 ≤ 120 := by
  have h := g_two_mul_central_prime_power_le_of_sylow_squares (p := 5) (q := 3) (a := 3) (B := 12)
    Nat.prime_five Nat.prime_three (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (fun _ _ _ hK S => (sylow_action_bounds_order_twenty_seven hK S).1.2)
  exact h.trans (Nat.mul_le_mul_left _ g_twenty_seven_le_five)

/-- At most 64 isomorphism classes have order 306. -/
theorem g_three_hundred_six_le_64 : g 306 ≤ 64 := by
  have h := g_two_mul_central_prime_power_le_of_sylow_squares (p := 17) (q := 3) (a := 2) (B := 16)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (fun K _ _ hK S => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Finite (MulAut K) := Finite.of_injective
        (fun f : MulAut K => (f : K → K)) DFunLike.coe_injective
      have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_three hK S
      have hpart : (2 : ℕ) ^ ((3 ^ 2 - 1) * (3 ^ 2 - 3)).factorization 2 = 16 := by decide +kernel
      rw [hpart] at hd
      exact (Finite.card_subtype_le _).trans (Nat.le_of_dvd (by decide) hd))
  rw [g_prime_sq Nat.prime_three] at h
  exact h

/-- At most 128 isomorphism classes have order 350. -/
theorem g_three_hundred_fifty_le_128 : g 350 ≤ 128 := by
  have h := g_two_mul_central_prime_power_le_of_sylow_squares (p := 7) (q := 5) (a := 2) (B := 32)
    Nat.prime_seven Nat.prime_five (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (fun K _ _ hK S => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Finite (MulAut K) := Finite.of_injective
        (fun f : MulAut K => (f : K → K)) DFunLike.coe_injective
      exact (Finite.card_subtype_le _).trans (card_sylow_two_mulAut_twenty_five_le hK S))
  rw [g_prime_sq Nat.prime_five] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_seventy_le_120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_seventy_le_120

/-- info: 'Erdos1160.g_three_hundred_six_le_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_six_le_64

/-- info: 'Erdos1160.g_three_hundred_fifty_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_fifty_le_128
