module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Arithmetic for the outer subgroup inventory of a socle
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem pow_le_two_pow_add_mul_factorial (k z : ℕ) :
    k ^ z ≤ 2 ^ (k + z) * z.factorial := by
  calc
    _ ≤ (k + z + 1 - z) ^ z := Nat.pow_le_pow_left (by omega) _
    _ ≤ (k + z).descFactorial z := Nat.pow_sub_le_descFactorial _ _
    _ = z.factorial * (k + z).choose z := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ z.factorial * 2 ^ (k + z) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := Nat.mul_comm _ _

/-- The number of tuples of length z from k choices is at most four
to the power k times z factorial. -/
theorem pow_le_four_pow_mul_factorial (k z : ℕ) :
    k ^ z ≤ 4 ^ k * z.factorial := by
  induction z with
  | zero => simpa using (Nat.one_le_pow k 4 (by decide))
  | succ z ih =>
    by_cases hz : z + 1 ≤ k
    · refine (pow_le_two_pow_add_mul_factorial k (z + 1)).trans ?_
      apply Nat.mul_le_mul_right
      calc
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
        _ = _ := by rw [pow_mul]; rfl
    · rw [pow_succ, Nat.factorial_succ]
      calc
        _ ≤ (4 ^ k * z.factorial) * (z + 1) :=
          Nat.mul_le_mul ih (by omega)
        _ = _ := by ring

private theorem factorial_card_le_prod_of_pos (s : Finset ℕ)
    (hpos : ∀ a ∈ s, 0 < a) : s.card.factorial ≤ ∏ a ∈ s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hn : a ∉ s := fun h => (hlt a h).false
    have ha0 : 0 < a := hpos _ (mem_insert_self _ _)
    have hs : s ⊆ Ico 1 a := fun b hb =>
      mem_Ico.mpr ⟨hpos b (mem_insert_of_mem hb), hlt b hb⟩
    have hcard : s.card ≤ a - 1 := by
      simpa only [Nat.card_Ico] using card_le_card hs
    have hprod := ih (fun b hb => hpos b (mem_insert_of_mem hb))
    rw [card_insert_of_notMem hn, Nat.factorial_succ, prod_insert hn]
    exact Nat.mul_le_mul (by omega) hprod

/-- The factorial of the number of distinct prime divisors is at most
the original positive integer. -/
theorem primeFactors_card_factorial_le {n : ℕ} (hn : 0 < n) :
    n.primeFactors.card.factorial ≤ n :=
  (factorial_card_le_prod_of_pos n.primeFactors (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)).trans
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

/-- The prime power dividing a permutation group order is at most two
raised to the permutation degree. -/
theorem pow_factorial_factorization_le_two_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ^ (k.factorial.factorization p) ≤ 2 ^ k := by
  let : Fact p.Prime := ⟨hp⟩
  have hpbase : p ≤ 2 ^ (p - 1) := by
    have hlt := (p - 1).lt_two_pow_self
    omega
  have hlegendre : (p - 1) * padicValNat p k.factorial ≤ k := by
    rw [sub_one_mul_padicValNat_factorial k]
    exact Nat.sub_le _ _
  rw [Nat.factorization_def _ hp]
  calc
    _ ≤ (2 ^ (p - 1)) ^ padicValNat p k.factorial := Nat.pow_le_pow_left hpbase _
    _ = 2 ^ ((p - 1) * padicValNat p k.factorial) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlegendre

/-- Bound the outer subgroup inventory after charging one Sylow choice
for each prime divisor and the remaining generator entries. -/
theorem outer_socle_inventory_bound {D l k t z : ℕ}
    (hD : 4 ^ k ≤ D) (ht : 2 ^ t ≤ l) (hz : z.factorial ≤ l) (hzt : z ≤ t) :
    (D ^ 2 * k.factorial) ^ z * (D ^ 2 * 2 ^ k) ^ (t - z) ≤
      D ^ (2 * t + k) * l ^ (2 * k) := by
  have hk : k.factorial ^ z ≤ D ^ k * l ^ k := calc
    _ ≤ (k ^ k) ^ z := Nat.pow_le_pow_left (Nat.factorial_le_pow k) _
    _ = (k ^ z) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ ≤ (4 ^ k * z.factorial) ^ k :=
      Nat.pow_le_pow_left (pow_le_four_pow_mul_factorial k z) _
    _ ≤ (D * l) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hD hz) _
    _ = _ := mul_pow _ _ _
  have hl : (2 ^ k) ^ (t - z) ≤ l ^ k := calc
    _ = (2 ^ (t - z)) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ ≤ (2 ^ t) ^ k :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.sub_le _ _)) _
    _ ≤ _ := Nat.pow_le_pow_left ht _
  calc
    _ = D ^ (2 * t) * (k.factorial ^ z * (2 ^ k) ^ (t - z)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [show 2 * t = 2 * z + 2 * (t - z) by omega, pow_add]
      ring
    _ ≤ D ^ (2 * t) * (D ^ k * l ^ k * l ^ k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hl)
    _ = _ := by rw [pow_add, show 2 * k = k + k by omega, pow_add]; ring

end Erdos1160

/-- info: 'Erdos1160.outer_socle_inventory_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.outer_socle_inventory_bound
