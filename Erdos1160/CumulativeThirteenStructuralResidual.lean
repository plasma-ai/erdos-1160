module

public import Erdos1160.CumulativeThirteenPrimeResidual
public import Erdos1160.SimpleSylowDivisorSolvability
public import Erdos1160.FiniteOddNonsolvableCounts
public import Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.CumulativeThirteenPrimeResidual

public section

open Finset

namespace Erdos1160.SeedThirteen

def solvableCost (n : ℕ) : ℕ := solvableChiefCountTable refinedChiefActionCount 13 n

@[expose] def solvableThreshold (n : ℕ) : ℕ := if 8 ∣ n then 2 ^ 81 else 2 ^ 76

/-- The orders at which the elementary chief-factor recurrence exceeds the local allowance. -/
@[expose] def solvableResidual : Finset ℕ := residual.filter fun n => solvableThreshold n < solvableCost n

@[expose] def sylowNecessary (m : ℕ) : Prop :=
  2 < m.primeFactors.card ∧ (∀ a ∈ cumulativeTwelveSimpleDivisorOrders, ¬ m ∣ a) ∧
    ∀ p ∈ m.primeFactors,
    ∃ r ∈ (m / p ^ m.factorization p).divisors,
      1 < r ∧ r ≡ 1 [MOD p] ∧ (32 < r ∨ m ∣ r.factorial) ∧
      (m.factorization p = 1 → ¬ (m / r).Coprime (p - 1) ∧
        (r = p + 1 → m / r ∣ p * (p - 1)))

instance (m : ℕ) : Decidable (sylowNecessary m) := by
  unfold sylowNecessary
  infer_instance

/-- At these orders, at least one divisor passes the elementary simple-group tests. -/
@[expose] def nonsolvableResidual : Finset ℕ :=
  residual.filter fun n => ∃ m ∈ n.divisors, sylowNecessary m

private theorem nonsolvable_zero {n : ℕ} (hr : n ∈ residual) (hn : n ∉ nonsolvableResidual) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hpos : 0 < n := by
    have h := (mem_Ico.mp (show n ∈ Ico 4097 8192 from residual_subset_upper hr)).1
    omega
  have hs (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
    refine isSolvable_of_simple_divisor_orders (n := n) ?_ G hG
    intro H hd hsimple
    let : IsSimpleGroup H := hsimple
    by_contra hns
    apply hn
    refine mem_filter.mpr ⟨hr, Nat.card H, Nat.mem_divisors.mpr ⟨hd, hpos.ne'⟩, ?_⟩
    refine ⟨lt_of_not_ge (fun h => hns (isSolvable_of_primeFactors_card_le_two H h)), ?_, ?_⟩
    · intro a ha hm
      exact hns (isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder ha H hm)
    · intro p hp
      obtain ⟨r, hr', hmod, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
      exact ⟨r, hr', hgt, hmod, Or.inr hfac, hprime⟩
  have hnone : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    exact hns (hs G hG)
  simp [gWith, hnone]

private theorem div_eight_card_le (s : Finset ℕ) (hs : s ⊆ upper) :
    (s.filter fun n => 8 ∣ n).card ≤ 511 := by
  have hcard : (s.filter fun n => 8 ∣ n).card ≤ (Ico 513 1024).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / 8)
    · intro n hn
      obtain ⟨hmem, hdiv⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 4097 8192 from hs hmem)
      have he : n / 8 * 8 = n := Nat.div_mul_cancel hdiv
      change n / 8 ∈ Ico 513 1024
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro x hx y hy hxy
      change x / 8 = y / 8 at hxy
      have h₁ : x / 8 * 8 = x := Nat.div_mul_cancel (mem_filter.mp hx).2
      have h₂ : y / 8 * 8 = y := Nat.div_mul_cancel (mem_filter.mp hy).2
      exact h₁.symm.trans ((congrArg (fun z : ℕ => z * 8) hxy).trans h₂)
  exact hcard.trans_eq (by rw [Nat.card_Ico])

private theorem threshold_sum_le (s : Finset ℕ) (f : ℕ → ℕ)
    (hlarge : (s.filter fun n => 8 ∣ n).card ≤ 511)
    (hsmall : (s.filter fun n => ¬8 ∣ n).card ≤ 4095)
    (hle : ∀ n ∈ s, f n ≤ solvableThreshold n) :
    ∑ n ∈ s, f n ≤ 1544931639603770170951073792 := by
  have h₁ : (∑ n ∈ s.filter (fun n => 8 ∣ n), f n) ≤ 511 * 2 ^ 81 := by
    refine uniform_sum_le hlarge fun n hn => ?_
    obtain ⟨hs, hd⟩ := mem_filter.mp hn
    simpa only [solvableThreshold, ite_eq_left hd] using hle n hs
  have h₂ : (∑ n ∈ s.filter (fun n => ¬8 ∣ n), f n) ≤ 4095 * 2 ^ 76 := by
    refine uniform_sum_le hsmall fun n hn => ?_
    obtain ⟨hs, hd⟩ := mem_filter.mp hn
    simpa only [solvableThreshold, ite_eq_right hd] using hle n hs
  exact (sum_filter_add_sum_filter_not s (fun n => 8 ∣ n) f).symm.trans_le
    ((Nat.add_le_add h₁ h₂).trans_eq (by decide))

private theorem small_solvable_sum :
    (∑ n ∈ residual \ solvableResidual, gWith (fun G => Group.IsSolvable G) n) ≤
      1544931639603770170951073792 := by
  let S := residual \ solvableResidual
  have hs : S ⊆ upper := (show S ⊆ residual from sdiff_subset).trans residual_subset_upper
  have hsmall : (S.filter fun n => ¬8 ∣ n).card ≤ 4095 := by
    apply (card_le_card ((filter_subset _ S).trans hs)).trans_eq
    change (Ico 4097 8192).card = 4095
    rw [Nat.card_Ico]
  apply threshold_sum_le S _ (div_eight_card_le S hs) hsmall
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ico.mp (show n ∈ Ico 4097 8192 from hs hn)
  have hcost := gWith_solvable_le_chief_count_table refinedChiefActionCount
    gWith_solvable_le_sum_refined_chief_factors 13 n (by omega) (by omega)
  refine hcost.trans (le_of_not_gt fun h => ?_)
  exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1, h⟩)

private theorem family_sum_le (s a b : Finset ℕ) (ha : a ⊆ s) (hb : b ⊆ s)
    (hsmall : (∑ n ∈ s \ a, gWith (fun G => Group.IsSolvable G) n) ≤
      1544931639603770170951073792)
    (hzero : (∑ n ∈ s \ b, gWith (fun G => ¬ Group.IsSolvable G) n) = 0)
    (hrem : (∑ n ∈ a, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ b, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      8081371848815013248362448250) : (∑ n ∈ s, g n) ≤ 9626303488418783419313522042 := by
  have h₁ := sum_sdiff ha (f := gWith (fun G => Group.IsSolvable G))
  have h₂ := sum_sdiff hb (f := gWith (fun G => ¬ Group.IsSolvable G))
  simp_rw [g_eq_solvable_add_nonsolvable, sum_add_distrib]
  omega

/-- These two remaining family subtotals suffice for the strict comparison through thirteen. -/
theorem finiteCumulative_fourteen_of_families
    (h : (∑ n ∈ solvableResidual, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n)
      ≤ 8081371848815013248362448250) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_residual
  have hn : (∑ n ∈ residual \ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hn => nonsolvable_zero (mem_sdiff.mp hn).1 (mem_sdiff.mp hn).2
  exact family_sum_le residual solvableResidual nonsolvableResidual (filter_subset _ _)
    (filter_subset _ _) small_solvable_sum hn h

end Erdos1160.SeedThirteen
