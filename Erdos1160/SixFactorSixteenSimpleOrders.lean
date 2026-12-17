module

public import Erdos1160.SixteenPrimePairsTable
public import Erdos1160.SimpleTwoPrimeCofactor
public import Erdos1160.FivePrimeFactorSocleMass
import all Erdos1160.SixteenPrimePairsTable
import all Erdos1160.FivePrimeFactorSimpleOrders
import Erdos1160.External.Burnside.Burnside
import all Erdos1160.SimpleSylowDivisorSolvability
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order1040Solvable
import Erdos1160.Order1232Count
import Erdos1160.FrobeniusSimpleOrderSieve
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.SimpleSylowAutomorphismOrder
import all Erdos1160.FivePrimeFactorSocleMass

/-! # Simple orders with six prime factors and a factor of sixteen -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem sixteenSylowCount_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G] (hn : ¬ Group.IsSolvable G)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hc : ¬ r ∣ 16 * p) (he : Nat.card G = r * (16 * p)) :
    SixteenSylowCount p r := by
  obtain ⟨t, hd, hhalf, hlt, hm⟩ := prime_mul_sylow_witness G hn hr (Nat.mul_pos (by decide) hp.pos) hc he
  by_cases hpt : p ∣ t
  · obtain ⟨u, hu⟩ := hpt
    have he : t = u * p := hu.trans (mul_comm _ _)
    rw [he] at hd hhalf hlt hm
    have hd' := Nat.dvd_of_mul_dvd_mul_right hp.pos hd
    rw [← mul_assoc] at hhalf
    have h2 := Nat.le_of_mul_le_mul_right hhalf hp.pos
    exact ⟨u, Nat.mem_divisors.mpr ⟨hd', by decide⟩, Or.inr ⟨by omega, hlt, hm⟩⟩
  · have hd' := (hp.coprime_iff_not_dvd.mpr hpt).symm.dvd_of_dvd_mul_right hd
    exact ⟨t, Nat.mem_divisors.mpr ⟨hd', by decide⟩, Or.inl ⟨hlt, hm⟩⟩

/-- Every nonabelian simple group of order sixteen times two primes has order 336. -/
theorem card_eq_336_of_simple_sixteen_mul_primes (S : FiniteGrp.{0}) [IsSimpleGroup S] (hn : ¬ Group.IsSolvable S)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (he : Nat.card S = 16 * p * q) : Nat.card S = 336 := by
  let n := 16 * p * q
  have hn0 : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hp2 : 2 < p := by
    by_contra! hh
    have h : p = 2 := Nat.le_antisymm hh hp.two_le
    exact hn (burnside_solvable (p := 2) (q := q) (a := 5) (b := 1) (by rw [he, h, pow_one]; rfl))
  have hpq' : p < q := by
    rcases hpq.eq_or_lt with h | h
    · exact (hn (burnside_solvable (p := 2) (q := p) (a := 4) (b := 2) (by rw [he, ← h]; ring))).elim
    · exact h
  have h16 (r : ℕ) (hr : r.Prime) (hh : 2 < r) : ¬ r ∣ 16 := by
    intro h
    have ht : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2^4 from h)
    exact (not_le_of_gt hh) (Nat.le_of_dvd (by decide) ht)
  have hw := sixteenSylowCount_of_simple S hn hq hp
    (fun h => (hp.dvd_mul.mp h).elim (h16 p hp hp2) (fun he => hpq'.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp he)))
    (by rw [he]; ring)
  have hw' := sixteenSylowCount_of_simple S hn hp hq
    (fun h => (hq.dvd_mul.mp h).elim (h16 q hq (by omega)) (fun he => (not_le_of_gt hpq') (Nat.le_of_dvd hp.pos he)))
    (by rw [he]; ring)
  obtain ⟨h1, h2⟩ := prime_pair_bounds_of_simple_cofactor S hn (by decide) hp hq hpq he
  have hlim : q < 129 := by rcases h2 with h | h <;> omega
  have hh := simple_sixteen_pair_cases ⟨p, by omega⟩ ⟨q, hlim⟩ hp hq hp2 hpq' hw' hw
  change n ∈ ({240, 336, 528, 560, 1040, 1104, 1232, 1456, 1520, 5104} : Finset ℕ) at hh
  change Nat.card S = n at he
  rw [← he] at hh
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h
  · exact (simple_order_sylow_contradiction hn h (p := 5) (by decide +kernel) (by decide +kernel)).elim
  · exact h
  · exact (simple_order_sylow_contradiction hn h (p := 11) (by decide +kernel) (by decide +kernel)).elim
  · exact (simple_order_sylow_contradiction hn h (p := 7) (by decide +kernel) (by decide +kernel)).elim
  · exact (hn (order1040_isSolvable h)).elim
  · exact (hn (isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder (n := 2208) (by decide +kernel) S (by rw [h]; decide))).elim
  · exact (false_of_proper_normal_size (order1232_has_normal_eleven S h) (by decide) (by rw [h]; decide)).elim
  · exact (simple_order_sylow_contradiction hn h (p := 7) (by decide +kernel) (by decide +kernel)).elim
  · exact (simple_order_sylow_contradiction hn h (p := 19) (by decide +kernel) (by decide +kernel)).elim
  · exact (hn (isSolvable_of_card_5104_or_6760 S (Or.inl h))).elim

/-- Every six-factor nonabelian simple order divisible by sixteen is 336. -/
theorem card_eq_336_of_simple_length_six_of_sixteen_dvd (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hn : ¬ Group.IsSolvable S) (hΩ : (Nat.card S).primeFactorsList.length = 6)
    (hd : 16 ∣ Nat.card S) : Nat.card S = 336 := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact Nat.card_pos.ne' hk
  have hl := (Nat.perm_primeFactorsList_mul (by decide : 16 ≠ 0) hk0).length_eq
  rw [← hk, hΩ, List.length_append, show (16 : ℕ).primeFactorsList.length = 4 by decide +kernel] at hl
  obtain ⟨p, q, hL⟩ := List.length_eq_two.mp (show k.primeFactorsList.length = 2 by omega)
  have hp := Nat.prime_of_mem_primeFactorsList (show p ∈ k.primeFactorsList by simp [hL])
  have hq := Nat.prime_of_mem_primeFactorsList (show q ∈ k.primeFactorsList by simp [hL])
  have hprod := Nat.prod_primeFactorsList hk0
  rw [hL] at hprod
  simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
  have hs := Nat.primeFactorsList_sorted k
  simp [hL] at hs
  exact card_eq_336_of_simple_sixteen_mul_primes S hn hp hq hs.1 (by rw [hk, ← hprod, mul_assoc])

/-- At the remaining order both required outer estimates hold. -/
theorem simple_factor_bounds_of_card_336 (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hn : ¬ IsMulCommutative S) (h : Nat.card S = 336) :
    Nat.card (OuterAutomorphismGroup S) ≤ (Nat.card S) ^ 2 ∧
      2 * ordProj[2] (Nat.card S) * ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S) ^ 2 := by
  have ha := card_mulAut_dvd_of_prime_successor_test (p := 7) (k := 48) (by decide) h
    (by decide) (by decide) (by decide +kernel)
  exact small_factor_aut_bound S hn h ha (by decide) (by decide) (by decide +kernel)

end Erdos1160
