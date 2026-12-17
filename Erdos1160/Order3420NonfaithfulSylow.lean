module

public import Erdos1160.FourSylowThree
public import Erdos1160.NormalPrime

import Erdos1160.OrderThreeHundredEightySylow
import all Erdos1160.OrderTenTwiceOddNormalPrime
import all Erdos1160.SixtyPrimeSylowFive
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# The Sylow nineteen action at order 3420

A nontrivial action on the Sylow nineteen subgroups has degree twenty.
Kernels of orders three and nine give quotients with a normal subgroup
of order nineteen, which lifts to the original group.
-/

public section

open Equiv Subgroup

namespace Erdos1160

private theorem lift_normal_nineteen {G : FiniteGrp.{0}} (K : Subgroup G) [K.Normal]
    {k : ℕ} (hk : Nat.card K = k) (hkpos : 0 < k) (hklt : k < 19)
    (hP : HasNormalPrime 19 (FiniteGrp.of (G ⧸ K))) : HasNormalPrime 19 G := by
  obtain ⟨P, hN, hcard⟩ := hP
  have hp : Nat.Prime 19 := by decide
  refine normal_prime_of_quotient_prime K hp hk (hp.coprime_iff_not_dvd.mpr ?_) ?_ P hN hcard
  · exact fun hd => (not_le_of_gt hklt) (Nat.le_of_dvd hkpos hd)
  · intro d hd hm
    have hlt : d < 19 := (Nat.le_of_dvd hkpos hd).trans_lt hklt
    change d % 19 = 1 % 19 at hm
    rwa [Nat.mod_eq_of_lt hlt] at hm

/-- Every group of order 1140 has a normal subgroup of order nineteen. -/
theorem order1140_has_normal_nineteen (G : FiniteGrp.{0}) (hG : Nat.card G = 1140) :
    HasNormalPrime 19 G := by
  rcases normal_five_or_normal_large_prime_of_sixty_mul (p := 19) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) G hG with h | h
  · obtain ⟨K, hN, hK⟩ := h
    let : K.Normal := hN
    have hQ : Nat.card (G ⧸ K) = 19 * 12 := by
      rw [← K.index_eq_card, K.index_eq_card_div, hG, hK]
    exact lift_normal_nineteen K hK (by decide) (by decide)
      (hasNormalPrime_of_unique_count_fin (p := 19) (m := 12) (by decide) (by decide)
        (by decide) (by decide +kernel) (FiniteGrp.of (G ⧸ K)) hQ)
  · exact h

/-- A group of order 3420 has a normal Sylow nineteen subgroup or acts
faithfully by conjugation on its twenty Sylow nineteen subgroups. -/
theorem order3420_normal_nineteen_or_faithful_sylow [Fact (Nat.Prime 19)]
    (G : FiniteGrp.{0}) (hG : Nat.card G = 3420) :
    HasNormalPrime 19 G ∨ Nat.card (Sylow 19 G) = 20 ∧
      Function.Injective (MulAction.toPermHom G (Sylow 19 G)) := by
  classical
  let P : Sylow 19 G := default
  have hP (Q : Sylow 19 G) : Nat.card Q = 19 ∧ Q.index = 180 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 180) hG (by decide)
  have hd : Nat.card (Sylow 19 G) ∣ 180 := (hP P).2 ▸ P.card_dvd_index
  have hcounts : ∀ d ∈ (180 : ℕ).divisors, d ≡ 1 [MOD 19] → d = 1 ∨ d = 20 := by
    decide +kernel
  rcases hcounts _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 19 G) with h | h
  · let : Subsingleton (Sylow 19 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 19 G)
  let K := f.ker
  let N := normalizer (P : Set G)
  have hKN : K ≤ N := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 19 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hN : Nat.card N = 171 := by
    have e := N.card_mul_index
    have hi : N.index = 20 := P.card_eq_index_normalizer.symm.trans h
    rw [hi, hG] at e
    omega
  have hKd : Nat.card K ∣ 171 := hN ▸ card_dvd_of_le hKN
  have hKnd : ¬ 19 ∣ Nat.card K := not_dvd_card_sylow_action_ker_of_card_eq_prime
    (fun Q => (hP Q).1) (by rw [h]; decide)
  have hcases : ∀ k ∈ (171 : ℕ).divisors, ¬ 19 ∣ k → k = 1 ∨ k = 3 ∨ k = 9 := by
    decide +kernel
  have hQ : Nat.card (G ⧸ K) = 3420 / Nat.card K := by
    rw [← K.index_eq_card, K.index_eq_card_div, hG]
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hKd, by decide⟩) hKnd with hk | hk | hk
  · exact Or.inr ⟨h, (MonoidHom.ker_eq_bot_iff f).mp (K.eq_bot_of_card_eq hk)⟩
  · rw [hk] at hQ
    exact Or.inl (lift_normal_nineteen K hk (by decide) (by decide)
      (order1140_has_normal_nineteen (FiniteGrp.of (G ⧸ K)) hQ))
  · rw [hk] at hQ
    exact Or.inl (lift_normal_nineteen K hk (by decide) (by decide)
      (order380_has_normal_nineteen hQ))

end Erdos1160

/-- info: 'Erdos1160.order1140_has_normal_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1140_has_normal_nineteen

/--
info: 'Erdos1160.order3420_normal_nineteen_or_faithful_sylow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3420_normal_nineteen_or_faithful_sylow
