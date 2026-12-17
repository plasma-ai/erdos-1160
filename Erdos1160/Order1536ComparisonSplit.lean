module

public import Erdos1160.Order1536MixedSylowCases
public import Erdos1160.Order1536RankSixCompleteBudget
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The remaining order-1536 counts

The mixed Sylow calculation and the checked rank-six budget give an
exhaustive decomposition of the remaining classes.
-/

@[expose] public section

open Equiv Finset GroupExtension

namespace Erdos1160

/-- The symmetric quotient branch has kernel of order sixty-four. -/
def HasSymmetricFourKernelSixtyFour (G : FiniteGrp.{0}) : Prop :=
  ∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 64

/-- A dihedral quotient with a kernel of order 256 and a prescribed number
of points fixed by the lifted rotation. -/
def HasDihedralKernel256RotationFixed (c : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧
    ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      Nat.card {x : K // S.conjAct d.rotation x = x} = c

/-- Every class without normal Sylow two lies in the normal Sylow three
family or one of the four mixed quotient families. -/
theorem order1536_nonnormal_two_le_mixed_sum :
    gWith (fun G => ¬ HasNormalSylowTwo G) 1536 ≤
      gWith HasNormalThree 1536 + gWith HasSymmetricFourKernelSixtyFour 1536 +
      (gWith (HasDihedralKernel256RotationFixed 1) 1536 +
        gWith (HasDihedralKernel256RotationFixed 4) 1536 +
        gWith (HasDihedralKernel256RotationFixed 16) 1536) := by
  classical
  let F : Fin 5 → FiniteGrp.{0} → Prop :=
    ![HasNormalThree, HasSymmetricFourKernelSixtyFour, HasDihedralKernel256RotationFixed 1,
      HasDihedralKernel256RotationFixed 4, HasDihedralKernel256RotationFixed 16]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1536) (P := fun G => ¬ HasNormalSylowTwo G) (by
    intro G hG h₂
    by_cases h₃ : HasNormalThree G
    · exact ⟨0, h₃⟩
    rcases order1536_mixed_sylow_cases G hG h₂ h₃ with hs | ⟨K, hK, S, d, hc⟩
    · exact ⟨1, hs⟩
    · rcases hc with h | h | h
      · exact ⟨2, K, hK, S, d, h⟩
      · exact ⟨3, K, hK, S, d, h⟩
      · exact ⟨4, K, hK, S, d, h⟩)
  simpa only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, add_assoc] using h

/-- The four remaining count bounds suffice for the exponent-eleven
order-1536 allowance. -/
theorem order1536_le_two_pow49_of_remaining_family_bounds
    (hlow : gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536 ≤ 2 ^ 47)
    (hthree : gWith HasNormalThree 1536 ≤ 2 ^ 48)
    (hsymmetric : gWith HasSymmetricFourKernelSixtyFour 1536 ≤ 2 ^ 44)
    (hdihedral : gWith (HasDihedralKernel256RotationFixed 1) 1536 +
      gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 2 ^ 46) :
    g 1536 ≤ 2 ^ 49 := by
  have hother : gWith (fun G => ¬ HasNormalSylowTwo G) 1536 ≤ 2 ^ 48 + 2 ^ 44 + 2 ^ 46 :=
    order1536_nonnormal_two_le_mixed_sum.trans
      (Nat.add_le_add (Nat.add_le_add hthree hsymmetric) hdihedral)
  exact (order1536_le_of_low_rank_and_nonnormal_bounds _ _ hlow hother).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_two_pow49_of_remaining_family_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_two_pow49_of_remaining_family_bounds
