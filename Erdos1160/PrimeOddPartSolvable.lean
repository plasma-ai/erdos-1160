module

public import Erdos1160.OddParts
public import Erdos1160.SevenSolvable
public import Erdos1160.SolvablePrimeAction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section

open Equiv MulAction

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] {p a : ℕ}

private theorem isSolvable_of_no_sylow_count_power [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : Nat.card G = 2 ^ a * p)
    (hpower : ∀ j ≤ a, 2 ^ j % p = 1 → j = 0) : Group.IsSolvable G := by
  let P : Sylow p G := Classical.choice inferInstance
  have hdiv : Nat.card (Sylow p G) ∣ 2 ^ a :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).2 ▸ P.card_dvd_index
  obtain ⟨j,hj,hcount⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdiv
  have hmod := card_sylow_modEq_one (G := G) (p := p)
  change Nat.card (Sylow p G) % p = 1 % p at hmod
  rw [hcount, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hmod
  rw [hpower j hj hmod, pow_zero] at hcount
  exact isSolvable_of_card_two_pow_mul_of_card_sylow_eq_one hp2 hG hcount

private theorem exponent_le_of_two_pow_dvd {n a b : ℕ} (h : 2 ^ a ∣ n) (hnext : ¬ 2 ^ (b + 1) ∣ n) :
    a ≤ b := by
  by_contra! hba
  exact hnext ((pow_dvd_pow 2 (show b + 1 ≤ a by omega)).trans h)

private theorem small_prime_sylow_count_power {p a : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13)
    (hd : 2 ^ a * p ∣ p.factorial) : ∀ j ≤ a, 2 ^ j % p = 1 → j = 0 := by
  have hdiv : 2 ^ a ∣ p.factorial := (dvd_mul_right (2 ^ a) p).trans hd
  intro j hj hmod
  rcases hp with rfl | rfl | rfl | rfl
  · have hj' := hj.trans (exponent_le_of_two_pow_dvd hdiv (show ¬ 2 ^ (1 + 1) ∣ (3 : ℕ).factorial by decide))
    interval_cases j <;> first | rfl | norm_num at hmod
  · have hj' := hj.trans (exponent_le_of_two_pow_dvd hdiv (show ¬ 2 ^ (3 + 1) ∣ (5 : ℕ).factorial by decide))
    interval_cases j <;> first | rfl | norm_num at hmod
  · have hj' := hj.trans (exponent_le_of_two_pow_dvd hdiv (show ¬ 2 ^ (8 + 1) ∣ (11 : ℕ).factorial by decide))
    interval_cases j <;> first | rfl | norm_num at hmod
  · have hj' := hj.trans (exponent_le_of_two_pow_dvd hdiv (show ¬ 2 ^ (10 + 1) ∣ (13 : ℕ).factorial by decide))
    interval_cases j <;> first | rfl | norm_num at hmod

/-- The Sylow two coset action shows that the five small odd-prime families are solvable. -/
theorem isSolvable_of_card_two_pow_mul_of_small_odd_prime
    (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hG : Nat.card G = 2 ^ a * p) : Group.IsSolvable G := by
  have hprime : p.Prime := by rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hp2 : p ≠ 2 := by omega
  have hodd : ¬ 2 ∣ p := by rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  let : Fact p.Prime := ⟨hprime⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨_,_,hquot,hdiv⟩ := exists_card_sylow_core_quotient P hG hodd
  apply (isSolvable_iff_sylow_core_quotient P).2
  by_cases h7 : p = 7
  · subst p
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd).2
    let e : G ⧸ (P : Subgroup G) ≃ Fin 7 := (Finite.equivFin _).trans
      (finCongr (P.index_eq_card.symm.trans hindex))
    let f := e.permCongrHom.toMonoidHom.comp (coreQuotientAction (P : Subgroup G))
    exact isSolvable_of_card_two_pow_mul_seven f
      (e.permCongrHom.injective.comp (coreQuotientAction_injective _)) hquot
  · have hp' : p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 := by omega
    exact isSolvable_of_no_sylow_count_power hp2 hquot (small_prime_sylow_count_power hp' hdiv)

/-- For each small odd-prime family the actual Sylow two coset image has order
dividing `p * (p - 1)`. -/
theorem card_sylow_two_core_quotient_dvd_of_small_odd_prime [Fact (Nat.Prime 2)] (P : Sylow 2 G)
    (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hG : Nat.card G = 2 ^ a * p) : Nat.card (G ⧸ P.normalCore) ∣ p * (p - 1) := by
  have hprime : p.Prime := by rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hodd : ¬ 2 ∣ p := by rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  let H := (P : Subgroup G)
  let X := G ⧸ H
  let Q := G ⧸ H.normalCore
  let : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).1
    (isSolvable_of_card_two_pow_mul_of_small_odd_prime hp hG)
  let : MulAction Q X := MulAction.compHom X (coreQuotientAction H)
  let : FaithfulSMul Q X := ⟨fun h => coreQuotientAction_injective H (Equiv.ext h)⟩
  let : IsPretransitive Q X := ⟨fun x y => by
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    exact ⟨QuotientGroup.mk' H.normalCore g, hg⟩⟩
  have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd).2
  have hcard : Nat.card X = p := H.index_eq_card.symm.trans hindex
  obtain ⟨_,_,_,_,hdiv⟩ := normal_cyclic_complement_and_order_of_solvable_prime_degree (G := Q) (X := X)
    (QuotientGroup.mk (1 : G) : X) hprime hcard
  exact hdiv

/-- At these odd parts the solvable class count equals the total class count. -/
theorem gWith_solvable_eq_g_of_small_odd_prime {n : ℕ}
    (hp : oddPart n = 3 ∨ oddPart n = 5 ∨ oddPart n = 7 ∨ oddPart n = 11 ∨ oddPart n = 13) :
    gWith (fun G => Group.IsSolvable G) n = g n := by
  have hset : {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G} =
      {G : FiniteGrp.{0} | Nat.card G = n} := by
    ext G
    exact ⟨fun h => h.1, fun h => ⟨h, isSolvable_of_card_two_pow_mul_of_small_odd_prime hp
      (h.trans (two_pow_mul_oddPart n).symm)⟩⟩
  unfold gWith g
  rw [hset]

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_eq_g_of_small_odd_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_eq_g_of_small_odd_prime

/-- info: 'Erdos1160.card_sylow_two_core_quotient_dvd_of_small_odd_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_core_quotient_dvd_of_small_odd_prime
