module

public import Erdos1160.RelativeBinaryCoreCount

import all Erdos1160.FixedSylowExtensionFiber
import all Erdos1160.FixedSylowQuotientCount
import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.OddPartTwoPrimesGeneration
import Erdos1160.SolvableOddHall
import Mathlib.Tactic.Ring

/-!
# Relative counts whose odd part is a prime times a prime power

One odd subgroup generates the core quotient together with a Sylow two
subgroup. Its restriction therefore costs at most one conjugator.
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance oddPartTwoPrimesRelativeCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem prime_times_prime_power_factors_length {r p v : ℕ}
    (hr : r.Prime) (hp : p.Prime) : (r * p ^ v).primeFactorsList.length = v + 1 := by
  have h := (Nat.perm_primeFactorsList_mul hr.ne_zero (pow_ne_zero v hp.ne_zero)).length_eq
  simpa only [List.length_append, Nat.primeFactorsList_prime hr, hp.primeFactorsList_pow,
    List.length_singleton, List.length_replicate, Nat.add_comm 1 v] using h

private theorem exists_odd_generating_subgroup_of_card_binary_mul_prime_times_prime_power
    {Q : Type} [Group Q] [Finite Q] {u r p v : ℕ}
    [Fact r.Prime] [Fact p.Prime] (hr2 : r ≠ 2) (hrp : r < p)
    (hQ : Nat.card Q = 2 ^ u * (r * p ^ v)) (P : Sylow 2 Q) :
    ∃ H : Subgroup Q, Group.IsSolvable H ∧ Odd (Nat.card H) ∧
      (Nat.card H).primeFactorsList.length ≤ v + 1 ∧ H ⊔ (P : Subgroup Q) = ⊤ := by
  have hr : r.Prime := Fact.out
  have hp : p.Prime := Fact.out
  have hrtwo := hr.two_le
  have hp2 : p ≠ 2 := by omega
  have hpOdd := hp.odd_of_ne_two hp2
  have hodd : Odd (r * p ^ v) := (hr.odd_of_ne_two hr2).mul hpOdd.pow
  by_cases hsolv : Group.IsSolvable Q
  · let : Group.IsSolvable Q := hsolv
    obtain ⟨H, hH⟩ := exists_odd_hall_of_solvable (G := Q)
    rw [hQ, oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hodd.not_two_dvd_nat] at hH
    have hP := (sylow_card_index_of_card_eq_prime_pow_mul P hQ hodd.not_two_dvd_nat).1
    have hgen : H ⊔ (P : Subgroup Q) = ⊤ :=
      (Subgroup.isComplement'_of_coprime (H := H) (K := (P : Subgroup Q))
        (by rw [hH, hP, hQ, mul_comm])
        (by
          rw [hH, hP]
          exact Nat.prime_two.coprime_pow_of_not_dvd hodd.not_two_dvd_nat)).sup_eq_top
    exact ⟨H, inferInstance, hH.symm ▸ hodd,
      by rw [hH, prime_times_prime_power_factors_length hr hp], hgen⟩
  · let D : Sylow p Q := default
    have hnd2 : ¬ p ∣ 2 ^ u := fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hndr : ¬ p ∣ r := fun hd =>
      hrp.ne' (((Nat.dvd_prime hr).mp hd).resolve_left hp.ne_one)
    have hnd : ¬ p ∣ 2 ^ u * r := fun hd => (hp.dvd_mul.mp hd).elim hnd2 hndr
    have hQ' : Nat.card Q = p ^ v * (2 ^ u * r) := by rw [hQ]; ring
    have hD : Nat.card D = p ^ v := (sylow_card_index_of_card_eq_prime_pow_mul D hQ' hnd).1
    let : Group.IsNilpotent D := D.isPGroup'.isNilpotent
    exact ⟨D, inferInstance, hD.symm ▸ hpOdd.pow,
      by rw [hD, hp.primeFactorsList_pow, List.length_replicate]; omega,
      sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_prime_times_prime_power
        hr2 hrp hQ hsolv P D⟩

private theorem gWith_extension_le_of_fixed_sylow_two_prime_times_prime_power
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {k u r p v : ℕ} [Fact r.Prime] [Fact p.Prime]
    (hr2 : r ≠ 2) (hrp : r < p) (hN : Nat.card N = 2 ^ k)
    (hQ : Nat.card Q = 2 ^ u * (r * p ^ v))
    (P : Sylow 2 Q) {E₀ : Type} [Group E₀] (R : GroupExtension N E₀ P) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤ 2 ^ (k ^ 2 + 2 * k * (v + 1)) := by
  obtain ⟨H, hsolv, hodd, hlength, hgen⟩ :=
    exists_odd_generating_subgroup_of_card_binary_mul_prime_times_prime_power hr2 hrp hQ P
  let : Group.IsSolvable H := hsolv
  let A := MulAut N ⧸ innerRange N
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_surjective _ (QuotientGroup.mk'_surjective (innerRange N))
  apply fixed_sylow_two_restrict_count_of_hom_bound N Q hN P R
  intro ρ
  refine (card_hom_with_fixed_sylow_two_le_of_solvable_odd_subgroup P H hgen
    hodd ρ (4 ^ k) (card_odd_pSubgroup_outer_le_four_pow N hN)).trans ?_
  calc
    _ ≤ 2 ^ (k ^ 2) * (4 ^ k) ^ (v + 1) :=
      Nat.mul_le_mul (card_outer_le_two_pow_square N hN)
        (Nat.pow_le_pow_right (by positivity) hlength)
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring

private theorem gWith_le_of_fixed_sylow_two_and_prime_times_prime_power_quotient
    (A Q : Type) [Group A] [Finite A] [Group Q] [Finite Q]
    {a u q r p v : ℕ} [Fact r.Prime] [Fact p.Prime]
    (hr2 : r ≠ 2) (hrp : r < p) (hq : q = r * p ^ v)
    (hA : Nat.card A = 2 ^ a) (hQ : Nat.card Q = 2 ^ u * q)
    (hqOdd : Odd q) (hu : u ≤ a) :
    gWith (HasEpiAndSylowModel (FiniteGrp.of A) (FiniteGrp.of Q)) (2 ^ a * q) ≤
      2 ^ (a * u + (a - u) ^ 2 + 2 * (a - u) * (v + 1)) := by
  refine (gWith_le_of_fixed_sylow_two_and_quotient_of_marked_fibers A Q
    hA hQ hqOdd hu (B := 2 ^ ((a - u) ^ 2 + 2 * (a - u) * (v + 1))) ?_).trans_eq ?_
  · intro N hN P E₀ _ R
    exact gWith_extension_le_of_fixed_sylow_two_prime_times_prime_power N Q
      hr2 hrp hN (hq ▸ hQ) P R
  · rw [← pow_add, add_assoc]

private theorem prime_times_prime_power_fixed_quotient_exponent_le {a u v : ℕ} (hu : u ≤ a) :
    a * u + (a - u) ^ 2 + 2 * (a - u) * (v + 1) ≤ a ^ 2 + 2 * a * (v + 1) := by
  have hsub : a - u ≤ a := Nat.sub_le _ _
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsub))
  calc
    _ ≤ a * u + a * (a - u) := by
      rw [pow_two]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub) _
    _ = _ := by rw [← mul_add, Nat.add_sub_of_le hu, pow_two]

/-- At odd part `q = r * p ^ v` for odd primes `r < p`, a fixed Sylow two
group leaves one quadratic action cost and a catalogue depending only on `q`. -/
theorem g_two_pow_mul_odd_prime_times_prime_power_le
    {q r p v : ℕ} (a : ℕ) (hr : r.Prime) (hp : p.Prime)
    (hr2 : r ≠ 2) (hrp : r < p) (hq : q = r * p ^ v) :
    g (2 ^ a * q) ≤ g (2 ^ a) *
      ((q + 1) * q.factorial ^ (q + v + 1) * 2 ^ (a ^ 2 + 2 * a * (v + 1))) := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  let : Fact p.Prime := ⟨hp⟩
  have hrtwo := hr.two_le
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd q := hq.symm ▸ (hr.odd_of_ne_two hr2).mul (hp.odd_of_ne_two hp2).pow
  let P (u : Fin (min a q + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧ HasCoreFreeQuotientAndSylowModel A E u q
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q) : ∃ u, P u E := by
    let T : Sylow 2 E := default
    obtain ⟨u, hua, hQ, hdvd⟩ := exists_card_sylow_core_quotient T hE hodd.not_two_dvd_nat
    have huq := two_pow_exponent_le_of_dvd_factorial ((dvd_mul_right (2 ^ u) q).trans hdvd)
    have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hE hodd.not_two_dvd_nat).1
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    have hQcore (U : Sylow 2 Q) : U.normalCore = ⊥ :=
      @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T U.normalCore
        U.toSubgroup.normalCore_normal (U.isPGroup'.to_le U.normalCore_le)
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua huq)⟩, FiniteGrp.of T, hT, Q, hQ, hQcore,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  let C := q.factorial ^ (q + v + 1) * 2 ^ (a ^ 2 + 2 * a * (v + 1))
  have hcount (u : Fin (min a q + 1)) : gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * C := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, hcore, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, hcore, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      have hu := Nat.le_of_lt_succ u.isLt
      have hua := hu.trans (min_le_left a q)
      have huq := hu.trans (min_le_right a q)
      have hfixed (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ (u : ℕ) * q) :
          gWith (HasEpiAndSylowModel A Q) (2 ^ a * q) ≤ 2 ^ (a ^ 2 + 2 * a * (v + 1)) :=
        (gWith_le_of_fixed_sylow_two_and_prime_times_prime_power_quotient A Q
          hr2 hrp hq hA hQ hodd hua).trans
          (Nat.pow_le_pow_right (by decide) (prime_times_prime_power_fixed_quotient_exponent_le hua))
      have hgroups := count_fixed_sylow_by_restricted_quotient A
        (fun Q => ∀ P : Sylow 2 Q, P.normalCore = ⊥)
        (2 ^ (u : ℕ) * q) (2 ^ a * q) _ (fun Q hQ _ => hfixed Q hQ)
      have hquot := gWith_binary_core_free_le_factorial_pow (u := (u : ℕ)) hodd
      refine hgroups.trans (Nat.mul_le_mul_right _ (hquot.trans ?_))
      have hlength : q.primeFactorsList.length = v + 1 := by
        rw [hq, prime_times_prime_power_factors_length hr hp]
      have hexp : (u : ℕ) + q.primeFactorsList.length ≤ q + v + 1 := by
        rw [hlength]
        omega
      exact Nat.pow_le_pow_right (by positivity) hexp
  have hg : g (2 ^ a * q) = gWith (fun _ => True) (2 ^ a * q) := by simp [g, gWith]
  calc
    _ = gWith (fun _ => True) (2 ^ a * q) := hg
    _ ≤ ∑ u : Fin (min a q + 1), gWith (P u) (2 ^ a * q) :=
      Higman.gWith_le_sum_of_order_cover P (fun E hE _ => hcover E hE)
    _ ≤ ∑ _u : Fin (min a q + 1), g (2 ^ a) * C := sum_le_sum fun u _ => hcount u
    _ = (min a q + 1) * (g (2 ^ a) * C) := by simp
    _ ≤ (q + 1) * (g (2 ^ a) * C) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_right a q))
    _ = _ := by dsimp [C]; ring

end Erdos1160

/--
info: 'Erdos1160.g_two_pow_mul_odd_prime_times_prime_power_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_odd_prime_times_prime_power_le
