module

public import Erdos1160.SylowCosetSimpleCensus
public import Erdos1160.CombinedSocleRemainder

/-!
# The large odd-part remainder after counting Sylow coset profiles
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The Sylow coset census admits every profile admitted by the regular census. -/
theorem socleTupleCostWith_sylowCoset_le_regular {k : ℕ} (s : Fin k → ℕ) (d : ℕ) :
    socleTupleCostWith sylowCosetSimpleCensus s d ≤ socleTupleCost s d := by
  unfold socleTupleCost socleTupleCostWith
  apply Nat.mul_le_mul_right
  exact Finset.prod_le_prod fun i _ => sylowCosetSimpleCensus_le_regular (s i)

theorem hasLowCostSocleProfile_sylowCoset_of_regular {b : ℕ} {E : FiniteGrp.{0}}
    (h : HasLowCostSocleProfile b E) : HasLowCostSocleProfileWith sylowCosetSimpleCensus b E := by
  obtain ⟨G, u, hG | ⟨j, s, hcost, hprofile⟩⟩ := h
  · exact ⟨G, u, Or.inl hG⟩
  · exact ⟨G, u, Or.inr ⟨j, s, (socleTupleCostWith_sylowCoset_le_regular _ _).trans hcost, hprofile⟩⟩

/-- At every exponent from 256 the enlarged terminal family costs one part in 256. -/
theorem mul_sum_binary_light_sylow_coset_profiles_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn
        (HasLowCostSocleProfileWith sylowCosetSimpleCensus (binaryLightSocleBits m))) n) ≤
      g (2 ^ m) := by
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm
    (binaryLightSocleBits_budget hm) _ (hasLowCostSocleProfileWith_mulEquiv_iff _ _)
  intro n hn _ _ _ d hd
  exact gWith_low_cost_radical_free_le_with _ gWith_simple_le_sylowCosetSimpleCensus _ d
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn)

/-- The eventual complement has twenty-nine parts in 256 after the three family charges. -/
theorem exists_largeOddPartRemainderBound_of_remaining_sylow_coset_profiles {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartAfterBoundedAndLowCostSocleWithAt
      sylowCosetSimpleCensus Q (binaryLightSocleBits m) m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_low_cost_socle_with _
    gWith_simple_le_sylowCosetSimpleCensus hpower Q binaryLightSocleBits
    ((eventually_ge_atTop 256).mono fun _ hm => binaryLightSocleBits_budget hm) hother

/-- The singleton profile of order 1092 meets the Sylow coset budget at exponent 256. -/
theorem socleTupleCostWith_sylowCoset_1092_le :
    socleTupleCostWith sylowCosetSimpleCensus (fun _ : Fin 1 => 1092) 1092 ≤
      2 ^ binaryLightSocleBits 256 * chiefFactorWeight 1092 := by
  have hcost : socleTupleCostWith sylowCosetSimpleCensus (fun _ : Fin 1 => 1092) 1092 =
      sylowCosetSimpleCensus 1092 := by
    simp [socleTupleCostWith]
  rw [hcost]
  apply sylowCosetSimpleCensus_1092_le.trans
  decide +kernel

set_option maxRecDepth 8192 in
/-- The regular tuple price for the same singleton profile exceeds this budget. -/
theorem socleTupleCost_regular_1092_gt :
    2 ^ binaryLightSocleBits 256 * chiefFactorWeight 1092 <
      socleTupleCost (fun _ : Fin 1 => 1092) 1092 := by
  have hcost : socleTupleCost (fun _ : Fin 1 => 1092) 1092 =
      (1092 : ℕ).factorial ^ (1092 : ℕ).primeFactorsList.length := by
    simp [socleTupleCost, socleTupleCostWith]
  rw [hcost]
  decide +kernel

end Erdos1160
