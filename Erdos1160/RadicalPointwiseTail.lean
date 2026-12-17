module

public import Erdos1160.LargeOddPartPrescribedSylow
public import Erdos1160.MarkedOddPointwise
public import Erdos1160.TrivialBinaryCoreCensus

import Erdos1160.FourPrimeFactorSimpleOrders
import Erdos1160.HigmanSimsFinite8192Endpoint
import all Erdos1160.OddHolomorphCensus
import Erdos1160.RadicalFreeSimpleTypeCensus
import Erdos1160.RelativeDyadicGapCount
import Erdos1160.RelativeSmallOddArithmetic
import all Erdos1160.SimpleChiefPointwise
import Erdos1160.SmallOddPartSumJoin
import Erdos1160.SmallValues

/-!
# The pointwise and cumulative tails from a radical-free count

In the intermediate range for the odd part, the binary core permits
a relative count. The powers of two at either end of each interval pay
for the outer action and the odd lifts.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem radical_free_count_le_bits (hcensus : RadicalFreeGroupCountBound)
    {d m : ℕ} (hd : 0 < d) (hm : d ≤ 2 ^ m) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ (2 * m ^ 2) := by
  by_cases h : 1 < d
  · have hf : d.primeFactorsList.length ≤ m :=
      (factors_le_log_bits hd).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le hd.ne').trans hm))
    rw [show 2 * m ^ 2 = m * (2 * m) by ring, pow_mul]
    exact (hcensus d h).trans ((Nat.pow_le_pow_left hm _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.mul_le_mul_left _ hf)))
  have he : d = 1 := by omega
  subst d
  have hle : gWith (fun G => solvableRadical G = ⊥) 1 ≤ g 1 :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1)
  rw [g_one] at hle
  exact hle.trans (Nat.two_pow_pos _)

private theorem relative_radical_bits_le {m k r t : ℕ} (hm : m = k + 1 + r)
    (hk : 35000 ≤ k) (h : (r = 16 ∧ t = 32) ∨ (r = 32 ∧ t = 90)) :
    9 * (relativeRadicalBits m t (2 * m ^ 2) + 2 * m) ≤ 2 * k ^ 2 * r := by
  subst m
  unfold relativeRadicalBits
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    nlinarith only [hk, Nat.mul_le_mul_right k hk]

private theorem weighted_intermediate_odd_part {a q m r t : ℕ} (hq : Odd q)
    (hsize : 2 ^ a * q ≤ 2 ^ m) (hm : 35740 ≤ m)
    (hr : 2 ^ r < q) (ht : q ≤ 2 ^ t) (h : (r = 16 ∧ t = 32) ∨ (r = 32 ∧ t = 90))
    (hD : ∀ d, d ∣ 2 ^ a * q → gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ (2 * m ^ 2)) :
    16 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let k := m - (r + 1)
  have he : m = k + 1 + r := by dsimp [k]; omega
  have ha : a ≤ k := by
    have hr' : 2 ^ (a + r) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_lt_mul_of_pos_left hr (Nat.two_pow_pos _)).trans_le hsize
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hr'
    omega
  have hc := (g_le_of_radical_free_divisor_count hq hsize ht hD).trans
    (Nat.mul_le_mul_right _ (g_pow_mono ha))
  apply count_le_of_relative_dyadic_gap powerUpperBound_finite_6144_endpoint (by omega) (by omega)
    ((by decide : 16 * 9 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by omega))) hc
  have hg := higmanExponent_add_relative_gap_ge k r (by omega)
  rw [← he] at hg
  apply le_trans _ hg
  have hcast := (Nat.cast_le (α := ℝ)).mpr (relative_radical_bits_le he (by omega) h)
  push_cast at hcast
  linarith only [hcast]

/-- A radical-free census pays for all the odd parts from thirty-three on. -/
theorem weighted_pointwise_of_radical_free_count (hcensus : RadicalFreeGroupCountBound)
    {n m : ℕ} (hn : 0 < n) (hnm : n < 2 ^ m) (hm : 35740 ≤ m) (hq : 33 ≤ oddPart n) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  by_cases hs : oddPart n ≤ 2 ^ 16
  · exact weighted_g_le_g_two_pow_of_odd_part_le_two_pow_sixteen hn hnm.le hm hq hs
  by_cases hl : 2 ^ 90 ≤ oddPart n
  · exact weighted_g_le_g_two_pow_of_large_odd_part hcensus (by omega) hn hnm hl
  have he := two_pow_mul_oddPart n
  have hsize := he.trans_le hnm.le
  have ho := odd_oddPart hn.ne'
  have hD (d : ℕ) (hd : d ∣ 2 ^ n.factorization 2 * oddPart n) :
      gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ (2 * m ^ 2) := by
    rw [he] at hd
    exact radical_free_count_le_bits hcensus (Nat.pos_of_dvd_of_pos hd hn)
      ((Nat.le_of_dvd hn hd).trans hnm.le)
  conv_lhs => rw [← he]
  by_cases h : oddPart n ≤ 2 ^ 32
  · exact weighted_intermediate_odd_part ho hsize hm (lt_of_not_ge hs) h (.inl ⟨rfl, rfl⟩) hD
  · exact weighted_intermediate_odd_part ho hsize hm (lt_of_not_ge h) (le_of_not_ge hl)
      (.inr ⟨rfl, rfl⟩) hD

/-- The radical-free count suffices for the pointwise comparison from exponent 35740. -/
theorem pointwise_of_radical_free_count (hcensus : RadicalFreeGroupCountBound)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 35740 ≤ m) : g n ≤ g (2 ^ m) := by
  by_cases hq : oddPart n < 33
  · exact g_le_g_two_pow_of_oddPart_lt_thirty_three hn hnm hm hq
  have hlt : n < 2 ^ m := hnm.lt_of_ne fun h => by
    rw [h, oddPart_two_pow] at hq
    omega
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
    (weighted_pointwise_of_radical_free_count hcensus hn hlt hm (le_of_not_gt hq))

/-- The radical-free count suffices for strict cumulative comparison from exponent 35740. -/
theorem cumulative_of_radical_free_count (hcensus : RadicalFreeGroupCountBound)
    {m : ℕ} (hm : 35740 ≤ m) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter (fun n => 33 ≤ oddPart n)
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans
    (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply erdos_1160_sum_lt_of_oddPart_ge_thirty_three hm
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    2 ^ m * (16 * ∑ n ∈ S, g n) = ∑ n ∈ S, 16 * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hI, hq⟩ := mem_filter.mp hn
      obtain ⟨hpos, hlt⟩ := mem_Ico.mp hI
      exact weighted_pointwise_of_radical_free_count hcensus (by omega) hlt hm hq
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ 2 ^ m * g (2 ^ m) := Nat.mul_le_mul_right _ hcard

/-- A uniform bound on simple types and two generators imply the
radical-free count needed for both tails. -/
theorem radical_free_count_of_simple_census
    (hr : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Group.rank H ≤ 2)
    (hc : ∀ s, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ 15) :
    RadicalFreeGroupCountBound := by
  intro d hd
  apply gWith_radical_free_le_of_simple_type_census hd
  · intro H hH ha
    let : IsSimpleGroup H := hH
    exact (card_outer_le_of_simple_rank_two H ha (hr H hH ha)).trans
      (Nat.le_self_pow (by decide) _)
  apply simple_type_census_of_sextic_bound
  intro s hs
  have h : 2 ≤ s := by
    by_contra! h
    interval_cases s <;> simp at hs
  exact (hc s).trans ((by decide : 15 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left h _))

end Erdos1160

/-- info: 'Erdos1160.pointwise_of_radical_free_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_radical_free_count

/-- info: 'Erdos1160.cumulative_of_radical_free_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_of_radical_free_count

/-- info: 'Erdos1160.radical_free_count_of_simple_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.radical_free_count_of_simple_census
