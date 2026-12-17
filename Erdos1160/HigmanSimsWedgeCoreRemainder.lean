module

public import Erdos1160.HigmanSimsWedgeCoreHeight
import all Erdos1160.RefinedBounds

/-! # The finite middle-rank count after the least-core height exclusion -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The remaining groups also fail the mixed digit estimate using the least-core cap. -/
def WedgeCoreHeightRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  OrdinaryThirdVariableHeightRemainder m G ∧ ¬ WedgeCoreHeightPaid m G

/-- The least-core height exclusion uses the same seven allowances at every finite exponent. -/
theorem powerUpperBound_257_sixteen_of_wedge_core_height
    (h : ∀ n, 256≤n → n<3007000000000 →
      (gWith (WedgeCoreHeightRemainder n) (2^n):ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_257_sixteen_of_ordinary_third_variable_height
  intro n hn hcut
  apply le_trans _ (h n hn hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  intro G hG hR
  refine ⟨hR,fun hp => ?_⟩
  rcases log_or_eightWedge_of_wedge_core_height hn hG hp with hlog | hw
  · exact hR.1.2.1 (hlog.rankLog hn).subsetLog
  · exact hR.1.1.1.2.1 hw

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_wedge_core_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_wedge_core_height
