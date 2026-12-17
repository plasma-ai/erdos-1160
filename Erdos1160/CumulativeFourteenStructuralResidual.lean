module

public import Erdos1160.CumulativeFourteenPrimeResidual
public import Erdos1160.SeedThirteenTransferRows
import all Erdos1160.SeedThirteenTransferRows
import all Erdos1160.CumulativeThirteenPrimeResidual
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import Erdos1160.FiniteOddOrderTheoremCount

public section

open Finset

namespace Erdos1160.SeedFourteen

noncomputable def solvableCost (n : ℕ) : ℕ := solvableChiefCountTable refinedChiefActionCount 14 n

@[expose] def solvableThreshold (n : ℕ) : ℕ :=
  if 32 ∣ n then 2 ^ 110 else if 8 ∣ n then 2 ^ 107 else 2 ^ 103

@[expose] noncomputable def solvableResidual : Finset ℕ :=
  residual.filter fun n => solvableThreshold n < solvableCost n

@[expose] def squareObstruction (m : ℕ) : Prop :=
  ∃ p ∈ m.primeFactors, m.factorization p = 2 ∧
    ∀ d ∈ (m / p ^ 2).divisors, 1 < d → d ≡ 1 [MOD p] →
      (m / p ^ 2 / d).Coprime ((p ^ 2 - 1) * (p ^ 2 - p))

instance decidableFourteenSquareObstruction (m : ℕ) : Decidable (squareObstruction m) := by
  unfold squareObstruction
  infer_instance

@[expose] def remainingNonsolvable (n : ℕ) : Prop := Even n ∧
  ¬ ∀ m ∈ n.divisors, ¬ SeedThirteen.sylowNecessary m ∨ m = 760 ∨ squareObstruction m

instance decidableFourteenRemainingNonsolvable (n : ℕ) : Decidable (remainingNonsolvable n) := by
  unfold remainingNonsolvable
  infer_instance

@[expose] noncomputable def nonsolvableResidual : Finset ℕ := residual.filter remainingNonsolvable

private theorem card_dvd_upper (k a : ℕ) (hk : k * a = 8192) (hk' : k * (2 * a) = 16384)
    (s : Finset ℕ) (hs : s ⊆ upper) : (s.filter fun n => k ∣ n).card ≤ a - 1 := by
  have hi : (s.filter fun n => k ∣ n).card ≤ (Ico (a + 1) (2 * a)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / k)
    · intro n hn
      obtain ⟨hsn, hd⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 8193 16384 from hs hsn)
      have he : k * (n / k) = n := Nat.mul_div_cancel' hd
      have h₁ : k * a < k * (n / k) := by omega
      have h₂ : k * (n / k) < k * (2 * a) := by omega
      exact mem_Ico.mpr ⟨Nat.lt_of_mul_lt_mul_left h₁, Nat.lt_of_mul_lt_mul_left h₂⟩
    · intro x hx y hy he
      change x / k = y / k at he
      exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
        ((congrArg (k * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
  rw [Nat.card_Ico] at hi
  omega

private theorem threshold_budget (s : Finset ℕ) (hs : s ⊆ upper) (f : ℕ → ℕ)
    (hf : ∀ n ∈ s, f n ≤ solvableThreshold n) :
    (∑ n ∈ s, f n) ≤ 580066773459635948289679413154414592 := by
  let t := s.filter fun n => ¬ 32 ∣ n
  have ht : t ⊆ upper := (filter_subset _ s).trans hs
  have h₁ : (∑ n ∈ s.filter (fun n => 32 ∣ n), f n) ≤ 255 * 2 ^ 110 := by
    apply SeedThirteen.uniform_sum_le (card_dvd_upper 32 256 (by decide) (by decide) s hs)
    intro n hn
    simpa only [solvableThreshold, ite_eq_left (mem_filter.mp hn).2] using hf n (mem_filter.mp hn).1
  have h₂ : (∑ n ∈ t.filter (fun n => 8 ∣ n), f n) ≤ 1023 * 2 ^ 107 := by
    apply SeedThirteen.uniform_sum_le (card_dvd_upper 8 1024 (by decide) (by decide) t ht)
    intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    simpa only [solvableThreshold, ite_eq_right he, ite_eq_left hd] using hf n hn
  have h₃ : (∑ n ∈ t.filter (fun n => ¬ 8 ∣ n), f n) ≤ 8191 * 2 ^ 103 := by
    have hs₃ : (t.filter (fun n => ¬ 8 ∣ n)).card ≤ 8191 :=
      (card_le_card ((filter_subset _ t).trans ht)).trans_eq (show (Ico 8193 16384).card = 8191 by
        rw [Nat.card_Ico])
    apply SeedThirteen.uniform_sum_le hs₃
    intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    simpa only [solvableThreshold, ite_eq_right he, ite_eq_right hd] using hf n hn
  have hx := sum_filter_add_sum_filter_not s (fun n => 32 ∣ n) f
  have hy := sum_filter_add_sum_filter_not t (fun n => 8 ∣ n) f
  change (∑ n ∈ s.filter (fun n => 32 ∣ n), f n) + (∑ n ∈ t, f n) = ∑ n ∈ s, f n at hx
  omega

private theorem small_solvable_sum :
    (∑ n ∈ residual \ solvableResidual, gWith (fun G => Group.IsSolvable G) n) ≤
      580066773459635948289679413154414592 := by
  have hs : residual \ solvableResidual ⊆ upper := sdiff_subset.trans (filter_subset _ _)
  apply threshold_budget _ hs
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 8193 16384 from hs hn)
  have hcost := gWith_solvable_le_chief_count_table refinedChiefActionCount
    gWith_solvable_le_sum_refined_chief_factors 14 n (by omega) (by omega)
  exact hcost.trans (le_of_not_gt fun h => (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1, h⟩))

private theorem excluded_nonsolvable_zero {n : ℕ} (hn : n ∈ residual \ nonsolvableResidual) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hr := (mem_sdiff.mp hn).1
  by_cases he : Even n
  · have hc : SeedThirteen.transferCertificate n := by
      by_contra h
      exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨hr, he, h⟩)
    have hlo := (mem_Ico.mp (show n ∈ Ico 8193 16384 from (filter_subset _ upper) hr)).1
    exact SeedThirteen.zero_of_transferCertificate (by omega) hc
  · exact gWith_nonsolvable_eq_zero_of_odd_order (Nat.not_even_iff_odd.mp he)

private theorem family_counts_le (s a b : Finset ℕ) (ha : a ⊆ s) (hb : b ⊆ s) (k : ℕ)
    (hsmall : (∑ n ∈ s \ a, gWith (fun G => Group.IsSolvable G) n) ≤ k)
    (hzero : (∑ n ∈ s \ b, gWith (fun G => ¬ Group.IsSolvable G) n) = 0) :
    (∑ n ∈ s, g n) ≤ k + ((∑ n ∈ a, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ b, gWith (fun G => ¬ Group.IsSolvable G) n)) := by
  have hs := sum_sdiff ha (f := gWith (fun G => Group.IsSolvable G))
  have hn := sum_sdiff hb (f := gWith (fun G => ¬ Group.IsSolvable G))
  simp_rw [g_eq_solvable_add_nonsolvable, sum_add_distrib]
  omega

/-- The remaining solvable and nonsolvable family counts imply the strict comparison through fourteen. -/
theorem finiteCumulative_fifteen_of_families (hprev : FiniteCumulative 14)
    (h : (∑ n ∈ solvableResidual, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
        2314822316595600623397639699543045337) : FiniteCumulative 15 := by
  apply finiteCumulative_fifteen_of_residual hprev
  have hz : (∑ n ∈ residual \ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hm => excluded_nonsolvable_zero hm
  exact (family_counts_le residual solvableResidual nonsolvableResidual
    (filter_subset _ _) (filter_subset _ _) _ small_solvable_sum hz).trans (Nat.add_le_add_left h _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_families
