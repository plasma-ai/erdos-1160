module

public import Erdos1160.FourPrimeFactorSimpleOrders
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SylowCore
import Mathlib.Tactic.Ring

/-! # A finite census for simple orders with five prime factors -/

@[expose] public section

namespace Erdos1160

private theorem prime_mul_sylow_witness (G : FiniteGrp.{0}) [IsSimpleGroup G] (hn : ¬ Group.IsSolvable G)
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hc : ¬ p ∣ m) (hG : Nat.card G = p * m) :
    ∃ t, t ∣ m ∧ 2 * t ≤ m ∧ p < t ∧ t ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  let t := Nat.card (Sylow p G)
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (by simpa only [pow_one] using hG) hc
  rw [pow_one] at hP
  have ht : 0 < t := Nat.card_pos
  have h1 : t ≠ 1 := false_of_unique_prime_sylow hn P hP
  have hd : t ∣ m := hidx ▸ P.card_dvd_index
  have he : t ≠ m := by
    intro he
    let N := Subgroup.normalizer (P : Set G)
    have hni : N.index = m := P.card_eq_index_normalizer.symm.trans he
    have hnc := N.card_mul_index
    rw [hni, hG] at hnc
    have hN : Nat.card N = p := Nat.eq_of_mul_eq_mul_right hm hnc
    apply false_of_coprime_prime_sylow_normalizer hn P hP
    change (Nat.card N).Coprime (p - 1)
    rw [hN]
    exact (Nat.coprime_self_sub_right hp.one_lt.le).mpr (by simp)
  have hmod : t ≡ 1 [MOD p] := card_sylow_modEq_one p G
  obtain ⟨u, hu⟩ := hd
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all
  refine ⟨t, ⟨u, hu⟩, hu ▸ (by simpa only [mul_comm t] using Nat.mul_le_mul_left t hu2), ?_, hmod⟩
  obtain ⟨z, hz⟩ := hmod.symm.dvd'
  have hz0 : 0 < z := by
    by_contra! hh
    have hzero : z = 0 := by omega
    rw [hzero, mul_zero] at hz
    omega
  have hle := Nat.le_mul_of_pos_right p hz0
  omega

private theorem sylow_count_multiple {c p t : ℕ} (hc : 0 < c) (hp : p.Prime)
    (ht : t ∣ c * p) (hbig : c < t) (hhalf : 2 * t ≤ c * p) :
    ∃ u, t = u * p ∧ 2 * u ≤ c := by
  have hpdiv : p ∣ t := by
    by_contra h
    have hd := ((hp.coprime_iff_not_dvd.mpr h).symm).dvd_of_dvd_mul_right ht
    exact (not_le_of_gt hbig) (Nat.le_of_dvd hc hd)
  obtain ⟨u, hu⟩ := hpdiv
  have he : t = u * p := hu.trans (mul_comm _ _)
  refine ⟨u, he, Nat.le_of_mul_le_mul_right (c := p) ?_ hp.pos⟩
  rw [mul_assoc, ← he]
  exact hhalf

private theorem paired_sylow_bound {c p q u v : ℕ} (hc : c ≤ 12) (hpq : p < q) (hp : 0 < p)
    (hu : 2 * u ≤ c) (hv : 2 * v ≤ c) (ht : q < u * p) (ht' : p < v * q)
    (hm : u * p ≡ 1 [MOD q]) (hm' : v * q ≡ 1 [MOD p]) : p ≤ 11 := by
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

/-- For a nonabelian simple group of order c*p*q, c≤12, the lesser prime is at most
eleven. The larger prime is at most 65. -/
theorem prime_pair_bounds_of_simple_small_cofactor (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) {c p q : ℕ} (hc : 0 < c) (hc12 : c ≤ 12)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hG : Nat.card G = c * p * q) :
    p ≤ 11 ∧ q ≤ 65 := by
  have hdist (r : ℕ) (hr : r.Prime) (hr12 : 11 < r) : ¬ r ∣ c := by
    intro hd
    have hle := Nat.le_of_dvd hc hd
    have he : r = 12 := by omega
    exact (by decide : ¬ Nat.Prime 12) (he ▸ hr)
  have hmid : p ≤ 11 := by
    by_contra! h
    have hcP := hdist p hp h
    have hcQ := hdist q hq (by omega)
    rcases hpq.eq_or_lt with he | hlt
    · subst q
      let : Fact p.Prime := ⟨hp⟩
      let P : Sylow p G := default
      obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := c) (by rw [hG]; ring) hcP
      let t := Nat.card (Sylow p G)
      have ht : 0 < t := Nat.card_pos
      have hle : t ≤ c := Nat.le_of_dvd hc (hidx ▸ P.card_dvd_index)
      have hp12 : p ≠ 12 := fun he => (by decide : ¬ Nat.Prime 12) (he ▸ hp)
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
      exact (not_le_of_gt h) (paired_sylow_bound hc12 hlt hp.pos hu hv hqt hpt' hm hm')
  refine ⟨hmid, ?_⟩
  by_contra! h
  have hqdiv : ¬ q ∣ c * p := fun hd => (hq.dvd_mul.mp hd).elim (hdist q hq (by omega))
    (fun hh => by have := Nat.le_of_dvd hp.pos hh; omega)
  obtain ⟨t, _, ht, hqt, _⟩ := prime_mul_sylow_witness G hn hq (Nat.mul_pos hc hp.pos) hqdiv (by rw [hG]; ring)
  have hle := Nat.mul_le_mul hc12 hmid
  omega

/-- Order five counted with multiplicity has only two remaining prime coordinates. -/
theorem order_shape_of_simple_factor_length_five (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) (hΩ : (Nat.card G).primeFactorsList.length = 5) :
    ∃ c p q, (c = 8 ∨ c = 12) ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≤ 11 ∧ q ≤ 65 ∧ Nat.card G = c * p * q := by
  obtain ⟨c, hc, k, hk⟩ : ∃ c, (c = 8 ∨ c = 12) ∧ ∃ k, Nat.card G = c * k := by
    rcases eight_or_twelve_dvd_card_of_nonsolvable G hn with hd | hd
    · exact ⟨8, Or.inl rfl, hd⟩
    · exact ⟨12, Or.inr rfl, hd⟩
  have hcpos : 0 < c := by rcases hc with rfl | rfl <;> decide
  have hc12 : c ≤ 12 := by rcases hc with rfl | rfl <;> decide
  have h3 : c.primeFactorsList.length = 3 := by rcases hc with rfl | rfl <;> decide +kernel
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact Nat.card_pos.ne' hk
  have hl := (Nat.perm_primeFactorsList_mul hcpos.ne' hk0).length_eq
  rw [← hk, hΩ, List.length_append, h3] at hl
  have htwo : k.primeFactorsList.length = 2 := by omega
  obtain ⟨p, q, hL⟩ := List.length_eq_two.mp htwo
  have hp := Nat.prime_of_mem_primeFactorsList (show p ∈ k.primeFactorsList by simp [hL])
  have hq := Nat.prime_of_mem_primeFactorsList (show q ∈ k.primeFactorsList by simp [hL])
  have hprod := Nat.prod_primeFactorsList hk0
  rw [hL] at hprod
  simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
  have hpq : p ≤ q := by
    have hs := Nat.primeFactorsList_sorted k
    simp [hL] at hs
    exact hs.1
  have he : Nat.card G = c * p * q := by rw [hk, ← hprod, mul_assoc]
  obtain ⟨h1, h2⟩ := prime_pair_bounds_of_simple_small_cofactor G hn hcpos hc12 hp hq hpq he
  exact ⟨c, p, q, hc, hp, hq, hpq, h1, h2, he⟩

end Erdos1160
