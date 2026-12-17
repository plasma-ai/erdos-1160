module

public import Erdos1160.HigmanSimsLogProfileBudget
import all Erdos1160.RefinedBounds

/-! # Eight-wedge row codes for a third subgroup of order four -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}}

/-- The stored power data and eight wedges per independent leading row fit the logarithmic digit budget. -/
def SimsEightWedgeBranch (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  let q := P.coreSize-2
  let r := P.layout.layerSize 2
  ∃ W : P.Witness G, HasSimsVariableWedgeLeadingSpan W.chart.firstBinaryTable q 8 ∧
    (↑(simsPowerArrayExponent P.layout P.radixExponent c+
      (W.decomposableBracketExponent q+2*8*d*q+(P.height 2-r)*(d.choose 2-r))):ℝ) ≤ simsLogProfileBudget m

def HasSimsEightWedgeProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3 ≤ j.val}) (P : SimsOuterProfile m d.val c.val.val), SimsEightWedgeBranch P G

/-- The actual eight-wedge codes use the other half of the same logarithmic profile allowance. -/
theorem gWith_simsEightWedgeProfile_le_half {m : ℕ} (hm : 256 ≤ m) :
    (gWith (HasSimsEightWedgeProfile m) (2^m):ℝ) ≤ 2^(higmanExponent (m+1)-m-1) := by
  classical
  apply gWith_log_profile_family_le_half hm (fun P => SimsEightWedgeBranch P)
  intro d c P _ _
  by_cases hx : ∃ H : FiniteGrp.{0}, Nat.card H=2^m ∧ SimsEightWedgeBranch P H
  · obtain ⟨H,_,W,_,hpaid⟩ := hx
    let q := P.coreSize-2
    let F (G : FiniteGrp.{0}) := ∃ V : P.Witness G, HasSimsVariableWedgeLeadingSpan V.chart.firstBinaryTable q 8
    have hcover : gWith (SimsEightWedgeBranch P) (2^m) ≤ gWith F (2^m) := by
      apply gWith_le_of_order_cover
      rintro G _ ⟨V,h,_⟩
      exact ⟨V,h⟩
    have hh := (Nat.cast_le (α := ℝ)).mpr (hcover.trans (gWith_simsVariableWedgeParityOuterProfile_le W q 8))
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpaid)
  · have he : {G : FiniteGrp.{0} | Nat.card G=2^m ∧ SimsEightWedgeBranch P G}=∅ :=
      Set.not_nonempty_iff_eq_empty.mp hx
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

/-- Both encoded families together cost one Higman allowance. -/
theorem gWith_simsLog_or_eightWedge_le_higman {m : ℕ} (hm : 256 ≤ m) :
    (gWith (fun G => HasSimsLogProfile m G ∨ HasSimsEightWedgeProfile m G) (2^m):ℝ) ≤
      2^(higmanExponent (m+1)-m) := by
  have h := gWith_le_add_of_cover (2^m) (P := fun G => HasSimsLogProfile m G ∨ HasSimsEightWedgeProfile m G)
    (Q := HasSimsLogProfile m) (R := HasSimsEightWedgeProfile m) (fun _ hp => hp)
  apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
  rw [Nat.cast_add]
  refine (add_le_add (gWith_simsLogProfile_le_half hm) (gWith_simsEightWedgeProfile_le_half hm)).trans_eq ?_
  calc
    _ = (2:ℝ)^((1:ℝ)) * 2^(higmanExponent (m+1)-m-1) := by rw [Real.rpow_one,two_mul]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring

end Erdos1160.Higman
