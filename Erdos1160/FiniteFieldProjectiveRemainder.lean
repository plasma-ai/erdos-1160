module

public import Erdos1160.FiniteFieldProjectiveCatalogue
public import Erdos1160.ProjectiveQuotientRemainder

/-!
# The large odd-part complement after the residue-ring and finite-field projective count
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Two binary-light radical quotient classes with independent uniform estimates. -/
def HasNormalizerProfileOrResidueOrFieldProjectiveQuotient (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m)) G ∨
    HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation G

theorem mul_sum_binary_light_normalizer_or_residue_or_field_projective_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) n) ≤ 2*g (2^m) := by
  classical
  let A := HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits m))
  let B := HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation
  let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m
  have hrow (n : ℕ) : gWith (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) n ≤
      gWith A n + gWith B n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![A, B]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
      (P := HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) (by
        rintro G _ (ha | hb)
        · exact ⟨0, ha⟩
        · exact ⟨1, hb⟩)
    simpa [X, Fin.sum_univ_two] using hh
  have hsum := sum_le_sum (s := s) fun n _ => hrow n
  rw [sum_add_distrib] at hsum
  have ha : 256 * (∑ n ∈ s, gWith A n) ≤ g (2^m) := mul_sum_binary_light_sylow_normalizer_profiles_le hm
  have hb : 256 * (∑ n ∈ s, gWith B n) ≤ g (2^m) := mul_sum_binary_light_small_residue_or_field_projective_le hm
  change 256 * (∑ n ∈ s, gWith (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) n) ≤ 2*g (2^m)
  omega

/-- The remaining 29/256 estimate excludes both counted radical quotient classes
on the binary-light rows. -/
theorem exists_largeOddPartRemainderBound_of_remaining_normalizer_residue_and_field_projective {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_light hpower Q _
    ((eventually_ge_atTop 256).mono fun _ hm => mul_sum_binary_light_normalizer_or_residue_or_field_projective_le hm)
    hother

/-- Each class surviving the enlarged catalogue already survived the residue-ring test. -/
theorem remainingAfterBoundedAndLight_residue_of_field (Q m n : ℕ) (G : FiniteGrp.{0})
    (h : remainingAfterBoundedAndLight (HasNormalizerProfileOrResidueOrFieldProjectiveQuotient m) Q m n G) :
    remainingAfterBoundedAndLight (HasNormalizerProfileOrSmallProjectiveQuotient m) Q m n G := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun ⟨ha, hq⟩ => h.2.2.2 ⟨ha, ?_⟩⟩
  exact hq.elim Or.inl (fun hr => Or.inr (Or.inl hr))

end Erdos1160
