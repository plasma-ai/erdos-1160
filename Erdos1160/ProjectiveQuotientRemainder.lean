module

public import Erdos1160.ProjectiveQuotientCatalogue
public import Erdos1160.SylowNormalizerSocleRemainder

/-!
# The large odd-part complement after the projective representation count
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Two binary-light radical quotient classes with independent uniform estimates. -/
def HasNormalizerProfileOrSmallProjectiveQuotient (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m)) G ∨
    HasSolvableRadicalQuotientIn HasSmallProjectiveRepresentation G

theorem mul_sum_binary_light_normalizer_or_small_projective_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasNormalizerProfileOrSmallProjectiveQuotient m) n) ≤ 2*g (2^m) := by
  classical
  let A := HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m))
  let B := HasSolvableRadicalQuotientIn HasSmallProjectiveRepresentation
  let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m
  have hrow (n : ℕ) : gWith (HasNormalizerProfileOrSmallProjectiveQuotient m) n ≤
      gWith A n + gWith B n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![A, B]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
      (P := HasNormalizerProfileOrSmallProjectiveQuotient m) (by
        rintro G _ (ha | hb)
        · exact ⟨0, ha⟩
        · exact ⟨1, hb⟩)
    simpa [X, Fin.sum_univ_two] using hh
  have hsum := sum_le_sum (s := s) fun n _ => hrow n
  rw [sum_add_distrib] at hsum
  have ha : 256 * (∑ n ∈ s, gWith A n) ≤ g (2^m) := mul_sum_binary_light_sylow_normalizer_profiles_le hm
  have hb : 256 * (∑ n ∈ s, gWith B n) ≤ g (2^m) := mul_sum_binary_light_small_projective_representation_le hm
  change 256 * (∑ n ∈ s, gWith (HasNormalizerProfileOrSmallProjectiveQuotient m) n) ≤ 2*g (2^m)
  omega

/-- The remaining 29/256 estimate excludes both counted radical quotient classes
on the binary-light rows. -/
theorem exists_largeOddPartRemainderBound_of_remaining_normalizer_and_small_projective {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_light hpower Q _
    ((eventually_ge_atTop 256).mono fun _ hm => mul_sum_binary_light_normalizer_or_small_projective_le hm)
    hother

end Erdos1160
