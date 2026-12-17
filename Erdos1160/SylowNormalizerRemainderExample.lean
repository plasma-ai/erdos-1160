module

public import Erdos1160.SylowNormalizerProfileExample

/-!
# A strict inclusion in the combined odd-part remainder
-/

@[expose] public section

namespace Erdos1160

/-- At exponent 256, the sharpened census removes an actual previously uncounted class
at order 6072 for every fixed odd-part cutoff. -/
theorem exists_order6072_in_coset_remainder_outside_normalizer_remainder :
    (6072 : ℕ) ∈ Finset.Ico 1 (2^256) ∧ 17 ≤ oddPart 6072 ∧
    ¬ (∃ a, PrimeCofactorChain a 6072) ∧
    ∃ S : FiniteGrp.{0}, Nat.card S = 6072 ∧ ∀ Q : ℕ,
      remainingAfterBoundedAndSocleWith sylowCosetSimpleCensus Q (binaryLightSocleBits 256) 256 6072 S ∧
      ¬ remainingAfterBoundedAndSocleWith sylowNormalizerSimpleCensus Q (binaryLightSocleBits 256) 256 6072 S := by
  have hodd : oddPart 6072 = 759 := by decide +kernel
  have hchain {a n : ℕ} (hc : PrimeCofactorChain a n) (he : n = 6072) : False := by
    cases hc with
    | twoPow =>
      have h := congrArg oddPart he
      rw [oddPart_two_pow, hodd] at h
      omega
    | @step p r hp _ hrp _ =>
      have hd : p ∈ (6072 : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, he ▸ dvd_mul_right p r, by decide⟩
      have hps : (6072 : ℕ).primeFactors = {2,3,11,23} := by decide +kernel
      simp only [hps, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
  have htwo : ¬ OddPrimeTimesPrimePower 759 := by
    rintro ⟨_, r, p, v, hr, hp, _, _, he⟩
    have hpr {l : ℕ} (hl : l.Prime) (hd : l ∣ 759) : l = r ∨ l = p := by
      rw [he] at hd
      rcases hl.dvd_mul.mp hd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl hr).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h))
    have h3 := hpr Nat.prime_three (by decide)
    have h11 := hpr (by decide : Nat.Prime 11) (by decide)
    have h23 := hpr (by decide : Nat.Prime 23) (by decide)
    omega
  obtain ⟨S, hS, hsimple, hn, hnew, hold⟩ := exists_simple_order6072_with_sylowNormalizer_profile
  let : IsSimpleGroup S := hsimple
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, _, hr, _⟩ := hasProductSocleProfile_singleton_of_simple S hn
  have hbot := hr (solvableRadical S) inferInstance inferInstance
  let V := FiniteGrp.of (S ⧸ solvableRadical S)
  let e : V ≃* S := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  have hquot (T : ℕ → ℕ) :
      HasSolvableRadicalQuotientIn (HasLowCostSocleProfileWith T (binaryLightSocleBits 256)) S ↔
        HasLowCostSocleProfileWith T (binaryLightSocleBits 256) S :=
    hasLowCostSocleProfileWith_mulEquiv_iff T _ V S e
  have hclass : largeOddPartOriginalRemainderClass 6072 S := by
    constructor
    · rintro ⟨N, hN, hsol, hcard⟩
      rw [hr N hN hsol, Subgroup.card_bot, hodd] at hcard
      omega
    · rintro ⟨⟨P, hP⟩, _⟩
      have hc : Nat.card P = 8 := by rw [P.card_eq_multiplicity, hS]; decide +kernel
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
      · rw [h, Subgroup.card_bot] at hc
        omega
      · rw [h, Subgroup.card_top, hS] at hc
        omega
  refine ⟨Finset.mem_Ico.mpr ⟨by decide, by decide +kernel⟩, by omega, fun ⟨_, hc⟩ => hchain hc rfl, S, hS, ?_⟩
  intro Q
  refine ⟨⟨hclass, ?_, ?_, fun h => hold ((hquot _).mp h.2)⟩,
    fun h => h.2.2.2 ⟨by decide +kernel, (hquot _).mpr hnew⟩⟩
  · rintro ⟨_, _, h⟩
    rw [hodd] at h
    exact (by decide +kernel : ¬ 9 * (759 : ℕ).primeFactors.card < 2 * (759 : ℕ).log2) h
  · rintro ⟨_, h⟩
    rw [hodd] at h
    exact htwo h

end Erdos1160
