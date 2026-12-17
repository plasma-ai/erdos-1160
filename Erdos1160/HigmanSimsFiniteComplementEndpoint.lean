module

public import Erdos1160.HigmanSimsFiniteRankBridge
public import Erdos1160.HigmanSimsFiniteSmallComplement
import Erdos1160.HigmanSimsFiniteCriticalEndpoint
import Erdos1160.HigmanSimsParityRankUnion

/-! # The finite binary count after covering large rank complements -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Above complement 65535 every group is covered by the rank or low flag count. -/
theorem not_deepOrdinaryThird_of_finite_large_complement {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 65536≤m-Group.rank G) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  by_cases hmid : m-Group.rank G+16384≤2*Group.rank G
  · exact not_deepOrdinaryThird_of_finite_wide_rank hG hz hmid h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have hp : ParityMiddleRankRemainder m G := h.1.1
  exact hp.2 (hasSimsParityRankBudgetProfile_of_finite_lowRank hG rfl hz (by omega))

/-- All ranks are covered from exponent 222767 onward. -/
theorem not_deepOrdinaryThird_of_finite_complement_endpoint {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 222767≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  by_cases hz : 65536≤m-Group.rank G
  · exact not_deepOrdinaryThird_of_finite_large_complement hG hz
  · exact not_deepOrdinaryThird_of_finite_small_complement hG hm (by omega)

/-- The coefficient-nine power bound starts at threshold 222768. -/
theorem powerUpperBound_finite_complement_endpoint : PowerUpperBound 222768 9 := by
  apply powerUpperBound_of_nonabelian (C := 8) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 2) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from
    (M := 222768) (C := 0) (by decide) (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · intro n hn _
    have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ False)}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,h,_⟩
      exact not_deepOrdinaryThird_of_finite_complement_endpoint hG (by omega) h
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- Only small rank complements remain in the finite middle-rank count. -/
def FiniteSmallComplementMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  FiniteMillionMiddleRankRemainder m G ∧ m-Group.rank G<65536

/-- The small-complement count and the predecessor table give the early power bound. -/
theorem powerUpperBound_56_sixteen_of_finite_small_complement (hU : TwoGroupCountsBelow 256)
    (h : ∀ n, 256≤n → n<222767 → (gWith (FiniteSmallComplementMiddleRankRemainder n) (2^n):ℝ)
      ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 56 16 := by
  apply powerUpperBound_56_sixteen_of_finite_critical_band hU
  intro n hn _
  have hdeep {G : FiniteGrp.{0}} (hr : FiniteMillionMiddleRankRemainder n G) :
      DeepOrdinaryThirdMiddleRankRemainder n G := hr.1.1.1.1.1.1.1.1
  by_cases hs : n<222767
  · apply le_trans _ (h n hn hs)
    apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
    intro G hG hr
    refine ⟨hr.1,?_⟩
    by_contra! hz
    exact not_deepOrdinaryThird_of_finite_large_complement hG hz (hdeep hr.1)
  · have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ FiniteCriticalBandMiddleRankRemainder n G}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,hr⟩
      exact not_deepOrdinaryThird_of_finite_complement_endpoint hG (by omega) (hdeep hr.1)
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_finite_complement_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_finite_complement_endpoint

/-- info: 'Erdos1160.powerUpperBound_56_sixteen_of_finite_small_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_sixteen_of_finite_small_complement
