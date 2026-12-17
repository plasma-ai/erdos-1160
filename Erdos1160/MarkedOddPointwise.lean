module

public import Erdos1160.SmallOddPartPointwiseJoin

import Erdos1160.HigmanSimsFinite8192Endpoint
import Erdos1160.RelativeDyadicGapCount
import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.VariableOddCoreCoefficient

/-!
# A marked Sylow bound for odd parts growing with the exponent

The quotient acts on the cosets of its binary Sylow subgroup. Marking
that subgroup by a map from the original Sylow group reduces the cost of
its action to one binary digit per generator and coset.
-/

@[expose] public section

namespace Erdos1160

private theorem marked_count_of_cost {a q m k t : ℕ} (hq : Odd q) (ha : a ≤ k)
    (he : m = k + 1 + t) (hk : 25018 ≤ k) (ht : 5 ≤ t)
    (hcost : 9 * (a + a * q + q * (q.log2 + 1) ^ 2 + a ^ 2 + a * (q.log2 + 3) + 2 * m) ≤
      2 * k ^ 2 * t) :
    16 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  have hc := (g_variable_odd_core_le (a := a) hq).trans
    (Nat.mul_le_mul (g_pow_mono ha) (variable_odd_core_coefficient_le_two_pow hq))
  apply count_le_of_relative_dyadic_gap powerUpperBound_finite_6144_endpoint (by omega) (by omega)
    ((by decide : 16 * 9 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by omega))) hc
  have hg := higmanExponent_add_relative_gap_ge k t (by omega)
  rw [← he] at hg
  apply le_trans _ hg
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcost
  push_cast at hcast
  push_cast
  linarith only [hcast]

private theorem marked_odd_cost_le {a q m k t : ℕ} (ha : a ≤ k) (hk : 35720 ≤ k)
    (hm : m = k + 1 + t) (hq : q.log2 ≤ 16)
    (h : (t = 5 ∧ q ≤ 512) ∨ (t = 9 ∧ q ≤ 16384) ∨ (t = 14 ∧ q ≤ 65536)) :
    9 * (a + a * q + q * (q.log2 + 1) ^ 2 + a ^ 2 + a * (q.log2 + 3) + 2 * m) ≤
      2 * k ^ 2 * t := by
  have hlog : (q.log2 + 1) ^ 2 ≤ 289 := Nat.pow_le_pow_left (by omega : q.log2 + 1 ≤ 17) _
  have h₁ := Nat.mul_le_mul ha (show q.log2 + 3 ≤ 19 by omega)
  have h₂ := Nat.mul_le_mul_left q hlog
  have h₃ := Nat.pow_le_pow_left ha 2
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    nlinarith only [ha, hm, h₁, h₂, h₃, h, Nat.mul_le_mul ha h, hk, Nat.mul_le_mul_right k hk]

private theorem marked_odd_pointwise {a q m t : ℕ} (hq : Odd q)
    (hsize : 2 ^ a * q ≤ 2 ^ m) (hm : 35740 ≤ m) (ht : 2 ^ t < q)
    (h : (t = 5 ∧ q ≤ 512) ∨ (t = 9 ∧ q ≤ 16384) ∨ (t = 14 ∧ q ≤ 65536)) :
    16 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let k := m - (t + 1)
  have he : m = k + 1 + t := by dsimp [k]; omega
  have ha : a ≤ k := by
    have ht' : 2 ^ (a + t) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos a)).trans_le hsize
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht'
    omega
  have hlog : q.log2 ≤ 16 := Nat.le_of_lt_succ ((Nat.log2_lt hq.pos.ne').mpr (by omega))
  exact marked_count_of_cost hq ha he (by omega) (by omega)
    (marked_odd_cost_le ha (by omega) he hlog h)

/-- The marked quotient pays for a sum over the whole dyadic interval when
the odd part lies between `33` and `2^16`. -/
theorem weighted_g_le_g_two_pow_of_odd_part_le_two_pow_sixteen {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 35740 ≤ m)
    (hs : 33 ≤ oddPart n) (hq : oddPart n ≤ 2 ^ 16) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  have he := two_pow_mul_oddPart n
  have hsize := he.trans_le hnm
  have ho := odd_oddPart hn.ne'
  conv_lhs => rw [← he]
  by_cases h : oddPart n ≤ 512
  · exact marked_odd_pointwise ho hsize hm (by omega : 2 ^ 5 < oddPart n) (.inl ⟨rfl, h⟩)
  by_cases h' : oddPart n ≤ 16384
  · exact marked_odd_pointwise ho hsize hm (by omega : 2 ^ 9 < oddPart n) (.inr (.inl ⟨rfl, h'⟩))
  exact marked_odd_pointwise ho hsize hm (by omega : 2 ^ 14 < oddPart n) (.inr (.inr ⟨rfl, hq⟩))

/-- For a large odd part, its logarithm gives enough room to pay for
the lower-order terms in the marked count. -/
private theorem marked_log_bound (t : ℕ) (ht : 16 ≤ t) :
    12 * (t + 1) ^ 2 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have ht' := Nat.mul_le_mul_right t ht
    nlinarith only [ht, ht', Nat.mul_le_mul_right t ht']

private theorem marked_long_cost {a q m k t : ℕ} (ha : a ≤ k) (hm : m = k + 1 + t)
    (ht : 16 ≤ t) (hlog : 84 * (t + 1) ^ 2 ≤ m) (hq : 7 * q ≤ m * t) :
    9 * (a + a * q + q * (t + 1) ^ 2 + a ^ 2 + a * (t + 3) + 2 * m) ≤
      2 * k ^ 2 * t := by
  have ham : a ≤ m := by omega
  have h1 : 84 * (t + 6) ≤ m := by nlinarith only [ht, hlog]
  have hk : 99 * m ≤ 100 * k := by nlinarith only [ht, hlog, hm]
  have h2 : 84 * (a + a * q + q * (t + 1) ^ 2 + a ^ 2 + a * (t + 3) + 2 * m) ≤
      85 * (m ^ 2 + m * q) := by
    nlinarith only [ham, Nat.mul_le_mul_right q ham, Nat.mul_le_mul_right (t + 3) ham,
      Nat.pow_le_pow_left ham 2, Nat.mul_le_mul_left m h1, Nat.mul_le_mul_left q hlog]
  nlinarith only [h2, Nat.mul_le_mul_left m hq, Nat.mul_le_mul_left (m ^ 2) ht,
    Nat.mul_le_mul_right t (Nat.pow_le_pow_left hk 2)]

private theorem weighted_large_marked {a q m : ℕ} (hq : Odd q)
    (hsize : 2 ^ a * q ≤ 2 ^ m) (hm : 35740 ≤ m) (hbig : 2 ^ 16 < q)
    (hlim : 7 * q ≤ m * q.log2) :
    16 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let t := q.log2
  have ht : 16 ≤ t := (Nat.le_log2 hq.pos.ne').mpr hbig.le
  have hpow : 2 ^ t < q := (Nat.log2_self_le hq.pos.ne').lt_of_ne fun he =>
    hq.not_two_dvd_nat (he ▸ dvd_pow (by decide : 2 ∣ 2) (by omega : t ≠ 0))
  have hlog : 84 * (t + 1) ^ 2 ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t)
    have := (marked_log_bound t ht).trans hpow.le
    change 7 * q ≤ m * t at hlim
    linarith only [this, hlim]
  let k := m - (t + 1)
  have hk : 99 * m ≤ 100 * k := by
    have : 100 * (t + 1) ≤ m := by nlinarith only [ht, hlog]
    dsimp [k]
    omega
  have he : m = k + 1 + t := by dsimp [k] at hk ⊢; omega
  have ha : a ≤ k := by
    have ht' : 2 ^ (a + t) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_lt_mul_of_pos_left hpow (Nat.two_pow_pos a)).trans_le hsize
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht'
    omega
  exact marked_count_of_cost hq ha he (by omega) (by omega)
    (marked_long_cost ha he ht hlog hlim)

/-- The marked Sylow bound applies to an interval of odd parts growing
with the exponent. -/
theorem weighted_marked_odd_part {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 35740 ≤ m) (hs : 33 ≤ oddPart n) (hq : 7 * oddPart n ≤ m * m.log2) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  by_cases h : oddPart n ≤ 2 ^ 16
  · exact weighted_g_le_g_two_pow_of_odd_part_le_two_pow_sixteen hn hnm hm hs h
  have hlim : 7 * oddPart n ≤ m * (oddPart n).log2 := by
    by_cases hq' : m ≤ oddPart n
    · have hlog := (Nat.le_log2 (by omega : oddPart n ≠ 0)).mpr
        ((Nat.log2_self_le (by omega : m ≠ 0)).trans hq')
      exact hq.trans (Nat.mul_le_mul_left m hlog)
    · have ht : 16 ≤ (oddPart n).log2 :=
        (Nat.le_log2 (by omega : oddPart n ≠ 0)).mpr (by omega)
      rw [mul_comm 7]
      exact Nat.mul_le_mul (by omega) (by omega)
  have he := two_pow_mul_oddPart n
  conv_lhs => rw [← he]
  exact weighted_large_marked (odd_oddPart hn.ne') (he.trans_le hnm) hm (by omega) hlim

end Erdos1160

/-- info: 'Erdos1160.weighted_marked_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_marked_odd_part
