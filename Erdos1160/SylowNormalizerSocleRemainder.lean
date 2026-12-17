module

public import Erdos1160.SylowNormalizerSimpleCensus
public import Erdos1160.SylowCosetSocleRemainder

/-!
# The large odd-part remainder after counting Sylow normalizer profiles
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The Sylow normalizer census covers every profile counted by the Sylow coset census. -/
theorem socleTupleCostWith_sylowNormalizer_le_coset {k : ℕ} (s : Fin k → ℕ) (d : ℕ) :
    socleTupleCostWith sylowNormalizerSimpleCensus s d ≤ socleTupleCostWith sylowCosetSimpleCensus s d := by
  unfold socleTupleCostWith
  apply Nat.mul_le_mul_right
  exact Finset.prod_le_prod fun i _ => sylowNormalizerSimpleCensus_le_coset (s i)

theorem hasLowCostSocleProfile_sylowNormalizer_of_coset {b : ℕ} {E : FiniteGrp.{0}}
    (h : HasLowCostSocleProfileWith sylowCosetSimpleCensus b E) :
    HasLowCostSocleProfileWith sylowNormalizerSimpleCensus b E := by
  obtain ⟨G, u, hG | ⟨j, s, hcost, hprofile⟩⟩ := h
  · exact ⟨G, u, Or.inl hG⟩
  · exact ⟨G, u, Or.inr ⟨j, s, (socleTupleCostWith_sylowNormalizer_le_coset _ _).trans hcost, hprofile⟩⟩

/-- At every exponent from 256 the enlarged terminal family costs one part in 256. -/
theorem mul_sum_binary_light_sylow_normalizer_profiles_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn
        (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m))) n) ≤
      g (2 ^ m) := by
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm
    (binaryLightSocleBits_budget hm) _ (hasLowCostSocleProfileWith_mulEquiv_iff _ _)
  intro n hn _ _ _ d hd
  exact gWith_low_cost_radical_free_le_with _ gWith_simple_le_sylowNormalizerSimpleCensus _ d
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn)

/-- The eventual complement has twenty-nine parts in 256 after the three family charges. -/
theorem exists_largeOddPartRemainderBound_of_remaining_sylow_normalizer_profiles {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartAfterBoundedAndLowCostSocleWithAt
      sylowNormalizerSimpleCensus Q (binaryLightSocleBits m) m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_low_cost_socle_with _
    gWith_simple_le_sylowNormalizerSimpleCensus hpower Q binaryLightSocleBits
    ((eventually_ge_atTop 256).mono fun _ hm => binaryLightSocleBits_budget hm) hother

/-- The order-6072 singleton profile fits the normalizer budget at exponent 256. -/
theorem socleTupleCostWith_sylowNormalizer_6072_le :
    socleTupleCostWith sylowNormalizerSimpleCensus (fun _ : Fin 1 => 6072) 6072 ≤
      2 ^ binaryLightSocleBits 256 * chiefFactorWeight 6072 := by
  have hcost : socleTupleCostWith sylowNormalizerSimpleCensus (fun _ : Fin 1 => 6072) 6072 =
      sylowNormalizerSimpleCensus 6072 := by simp [socleTupleCostWith]
  rw [hcost]
  have hc := sylowNormalizerSimpleCensus_prime_mul_adjacent
    (p := 23) (u := 11) (by decide) (by decide) (by decide)
  change sylowNormalizerSimpleCensus 6072 ≤ (24 : ℕ).factorial ^ (6072 : ℕ).primeFactorsList.length at hc
  apply hc.trans
  decide +kernel

set_option maxRecDepth 16384 in
/-- The previous coset census exceeds the same budget at the same order. -/
theorem socleTupleCostWith_sylowCoset_6072_gt :
    2 ^ binaryLightSocleBits 256 * chiefFactorWeight 6072 <
      socleTupleCostWith sylowCosetSimpleCensus (fun _ : Fin 1 => 6072) 6072 := by
  have hcost : socleTupleCostWith sylowCosetSimpleCensus (fun _ : Fin 1 => 6072) 6072 =
      sylowCosetSimpleCensus 6072 := by simp [socleTupleCostWith]
  rw [hcost]
  decide +kernel

end Erdos1160
