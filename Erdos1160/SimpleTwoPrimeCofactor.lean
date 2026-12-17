module

public import Erdos1160.FivePrimeFactorSimpleOrders
import all Erdos1160.FivePrimeFactorSimpleOrders
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SylowCore
import Mathlib.Tactic.Ring

/-! # A uniform finite bound for two prime divisors at a fixed cofactor -/

@[expose] public section

namespace Erdos1160

private theorem paired_sylow_bound_of_cofactor {c p q u v : ℕ} (hpq : p < q) (hp : 0 < p)
    (hu : 2 * u ≤ c) (hv : 2 * v ≤ c) (ht : q < u * p) (ht' : p < v * q)
    (hm : u * p ≡ 1 [MOD q]) (hm' : v * q ≡ 1 [MOD p]) : p < c := by
  obtain ⟨k, hk⟩ := hm.symm.dvd'
  obtain ⟨l, hl⟩ := hm'.symm.dvd'
  have he : u * p = q * k + 1 := by omega
  have he' : v * q = p * l + 1 := by omega
  have hklt : k < u := by
    by_contra! h
    have hle := Nat.mul_le_mul hpq.le h
    rw [mul_comm p u] at hle
    omega
  have hd : p ∣ v + k := by
    have heq : p * (u * v) = p * (k * l) + (v + k) := calc
      p * (u * v) = v * (u * p) := by ring
      _ = (v * q) * k + v := by rw [he]; ring
      _ = _ := by rw [he']; ring
    exact (Nat.dvd_add_right (dvd_mul_right p (k * l))).mp (heq ▸ dvd_mul_right p (u * v))
  have hvpos : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    rw [hz, zero_mul] at ht'
    omega
  have := Nat.le_of_dvd (by omega : 0 < v + k) hd
  omega

/-- For any cofactor c, the lesser prime belongs to the range up to c and the greater prime
satisfies q≤c or 2(q+1)≤c*p. This is a uniform finite census for each fixed cofactor. -/
theorem prime_pair_bounds_of_simple_cofactor (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) {c p q : ℕ} (hc : 0 < c)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hG : Nat.card G = c * p * q) :
    p ≤ c ∧ (q ≤ c ∨ 2 * (q + 1) ≤ c * p) := by
  have hmid : p ≤ c := by
    by_contra! h
    have hcP : ¬ p ∣ c := fun hd => (not_le_of_gt h) (Nat.le_of_dvd hc hd)
    have hcQ : ¬ q ∣ c := fun hd => (not_le_of_gt (h.trans_le hpq)) (Nat.le_of_dvd hc hd)
    rcases hpq.eq_or_lt with he | hlt
    · subst q
      let : Fact p.Prime := ⟨hp⟩
      let P : Sylow p G := default
      obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := c) (by rw [hG]; ring) hcP
      let t := Nat.card (Sylow p G)
      have ht : 0 < t := Nat.card_pos
      have hle : t ≤ c := Nat.le_of_dvd hc (hidx ▸ P.card_dvd_index)
      have hm : t % p = 1 % p := card_sylow_modEq_one p G
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp.one_lt] at hm
      let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hm.le
      let : (P : Subgroup G).Normal := P.normal_of_subsingleton
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with hb | ht
      · rw [hb, Subgroup.card_bot] at hP
        nlinarith
      · exact sylow_ne_top_of_not_solvable hn P ht
    · have hPQ : ¬ p ∣ q := fun hd => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
      have hQP : ¬ q ∣ p := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos hd)
      obtain ⟨t, hd, ht, hqt, hm⟩ := prime_mul_sylow_witness G hn hq (Nat.mul_pos hc hp.pos)
        (fun h => (hq.dvd_mul.mp h).elim hcQ hQP) (by rw [hG]; ring)
      obtain ⟨t', hd', ht', hpt', hm'⟩ := prime_mul_sylow_witness G hn hp (Nat.mul_pos hc hq.pos)
        (fun h => (hp.dvd_mul.mp h).elim hcP hPQ) (by rw [hG]; ring)
      obtain ⟨u, rfl, hu⟩ := sylow_count_multiple hc hp hd (by omega) ht
      obtain ⟨v, rfl, hv⟩ := sylow_count_multiple hc hq hd' (by omega) ht'
      exact (not_lt_of_ge h.le) (paired_sylow_bound_of_cofactor hlt hp.pos hu hv hqt hpt' hm hm')
  refine ⟨hmid, ?_⟩
  by_cases hqC : q ≤ c
  · exact Or.inl hqC
  have hqdiv : ¬ q ∣ c * p := fun hd => (hq.dvd_mul.mp hd).elim (fun hh => hqC (Nat.le_of_dvd hc hh))
    (fun hh => by have := Nat.le_of_dvd hp.pos hh; omega)
  obtain ⟨t, _, ht, hqt, _⟩ := prime_mul_sylow_witness G hn hq (Nat.mul_pos hc hp.pos) hqdiv (by rw [hG]; ring)
  exact Or.inr (by omega)

/-- The simple orders of the form c*p*q are bounded by c to the fourth power, with c arbitrary. -/
theorem card_le_cofactor_fourth_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G] (hn : ¬ Group.IsSolvable G)
    {c p q : ℕ} (hc : 0 < c) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hG : Nat.card G = c * p * q) :
    Nat.card G ≤ c ^ 4 := by
  obtain ⟨h1, h2⟩ := prime_pair_bounds_of_simple_cofactor G hn hc hp hq hpq hG
  have hle : c * p ≤ c ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left c h1
  have hqle : q ≤ c ^ 2 := by
    rcases h2 with h | h
    · exact h.trans (by simpa only [pow_one] using (Nat.pow_le_pow_right hc (by decide : 1 ≤ 2)))
    · omega
  rw [hG, show 4 = 2 + 2 by decide, pow_add]
  exact Nat.mul_le_mul hle hqle

end Erdos1160
