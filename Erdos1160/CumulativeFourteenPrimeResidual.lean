module

public import Erdos1160.Order16384DisjointLower
public import Erdos1160.CumulativeThirteenPrimeResidual
import all Erdos1160.CumulativeThirteenPrimeResidual
import all Erdos1160.CumulativeElevenUpperHalfRegular
import Erdos1160.CumulativePredecessor

public section

open Finset

set_option maxRecDepth 8192

namespace Erdos1160.SeedFourteen

@[expose] noncomputable def upper : Finset ℕ := Ico 8193 16384

private def smallCofactor (q : ℕ) : Bool := decide (q < 2048 ∧ q ≠ 1024)

noncomputable def regularPrime (n : ℕ) : Option ℕ := chooseSylowPrime n smallCofactor

@[expose] noncomputable def residual : Finset ℕ := upper.filter fun n => (regularPrime n).isNone

private theorem regular_sum : (∑ n ∈ upper \ residual, g n) ≤ 28318103800752091203247 := by
  have hbudget : cumulativeWithoutPredecessor 11 ≤ 1688921252814511 := by
    have ha := two_mul_cumulativeWithoutPredecessor_le_nonpower (m := 11) (by decide)
    have hb := SeedThirteen.lower_nonpowers
    change (∑ n ∈ Ico 1 (2 ^ 11) with oddPart n ≠ 1, g n) ≤ _ at hb
    omega
  have hs : (upper \ residual).card ≤ 8191 := (card_le_card (sdiff_subset : upper \ residual ⊆ upper)).trans_eq
    (show (Ico 8193 16384).card = 8191 by rw [Nat.card_Ico])
  refine (SeedThirteen.uniform_sum_le (k := 2047 * 1688921252814511) hs ?_).trans_eq (by decide)
  intro n hn
  obtain ⟨hu, hr⟩ := mem_sdiff.mp hn
  cases hp : regularPrime n with
  | none => exact (hr (mem_filter.mpr ⟨hu, by simp [hp]⟩)).elim
  | some p =>
    obtain ⟨ha, h⟩ := choose_sylow_prime_spec (show chooseSylowPrime n smallCofactor = some p from hp)
    have hq : n / p < 2048 ∧ n / p ≠ 1024 := of_decide_eq_true ha
    have hm : n / p ∈ (Ico 1 (2 ^ 11)).erase (2 ^ 10) :=
      mem_erase.mpr ⟨hq.2, mem_Ico.mpr ⟨h.2.2.1, hq.1⟩⟩
    have hsingle : g (n / p) ≤ cumulativeWithoutPredecessor 11 :=
      single_le_sum (fun _ _ => Nat.zero_le _) hm
    exact (g_le_of_sylow_prime_certificate h).trans
      (Nat.mul_le_mul (show n / p ≤ 2047 by omega) (hsingle.trans hbudget))

private theorem double_upper :
    (∑ n ∈ SeedThirteen.upper, g n) ≤ ∑ n ∈ upper.filter Even, g n := by
  refine sum_le_sum_of_injOn (fun n => 2 * n) (fun x _ y _ h => by
      change 2 * x = 2 * y at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h) ?_
    (fun n _ => g_le_g_two_mul n) (fun _ _ _ => Nat.zero_le _)
  rintro _ h
  obtain ⟨n, hn, rfl⟩ := mem_image.mp h
  obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 4097 8192 from hn)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨n, by omega⟩⟩

/-- Bound the earlier prefix using the exponent-twelve comparison and the order-12288 family. -/
theorem finiteCumulative_fifteen_of_weighted_upper (hprev : FiniteCumulative 14)
    (h : (∑ n ∈ upper, g n) + (∑ n ∈ upper.filter Even, g n) + g 12288 ≤
      8684667270165794669373359594365989528) : FiniteCumulative 15 := by
  have hp := hprev 12 (by decide) (by decide)
  have hthree := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 12) (by decide)
  have he := double_upper
  have h₁ := cumulativeWithoutPredecessor_succ (m := 13) (by decide)
  have h₂ := cumulativeWithoutPredecessor_succ (m := 12) (by decide)
  have h₃ := cumulative_eq_without_predecessor_add (m := 12) (by decide)
  change 2 * g 4096 ≤ g 12288 at hthree
  change (∑ n ∈ Ico 1 (2 ^ 12), g n) < g 4096 at hp
  rw [show (2 : ℕ) ^ 13 + 1 = 8193 by decide, show (2 : ℕ) ^ (13 + 1) = 16384 by decide,
    show (2 : ℕ) ^ (13 - 1) = 4096 by decide, ← upper] at h₁
  rw [show (2 : ℕ) ^ 12 + 1 = 4097 by decide, show (2 : ℕ) ^ (12 + 1) = 8192 by decide,
    show (2 : ℕ) ^ (12 - 1) = 2048 by decide, ← SeedThirteen.upper] at h₂
  have hbound : cumulativeWithoutPredecessor 14 ≤ 8684667270165794669373359594365989528 := by
    rw [show (2 : ℕ) ^ (12 - 1) = 2048 by decide] at h₃
    rw [show 13 + 1 = 14 by decide] at h₁
    rw [show 12 + 1 = 13 by decide] at h₂
    omega
  intro m hlo hhi
  by_cases hm : m = 14
  · subst m
    exact cumulative_lt_of_without_predecessor_lt (by decide) (hbound.trans_lt Higman.g_order16384_disjoint_gap_gt)
  · exact hprev m hlo (by omega)

/-- A single subtotal over the upper residual suffices along with the preceding comparisons. -/
theorem finiteCumulative_fifteen_of_residual (hprev : FiniteCumulative 14)
    (h : (∑ n ∈ residual, g n) ≤ 2894889090055236571687319112697459929) : FiniteCumulative 15 := by
  apply finiteCumulative_fifteen_of_weighted_upper hprev
  have hu := SeedThirteen.partition_cap (filter_subset _ upper : residual ⊆ upper) regular_sum h
  have he := sum_le_sum_of_subset (f := g) (filter_subset Even upper)
  have ht : g 12288 ≤ ∑ n ∈ upper, g n :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_Ico.mpr (show 8193 ≤ 12288 ∧ 12288 < 16384 by decide))
  omega

end Erdos1160.SeedFourteen
