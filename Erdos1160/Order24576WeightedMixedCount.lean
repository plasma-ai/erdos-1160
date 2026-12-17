module

public import Erdos1160.Order4096WeightedParentRanks
public import Erdos1160.Order24576MixedSylowCount
import all Erdos1160.Order24576MixedSylowCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Equiv Finset

namespace Erdos1160

private def weightedKernelCap (r : ℕ) : ℕ :=
  if r = 7 then 744231695136544637606700999770112
  else if r = 8 then 1555682807577722455692060655616
  else order4096RankCap r

private theorem weighted_kernel_cap_le (r : ℕ) (hr : r ≤ 12) :
    gWith (fun N => Group.rank N = r) 4096 ≤ weightedKernelCap r := by
  by_cases h7 : r = 7
  · subst r
    exact order4096_rank_seven_weighted_parents_le
  by_cases h8 : r = 8
  · subst r
    exact order4096_rank_eight_weighted_parents_le
  simpa only [weightedKernelCap, ite_eq_right h7, ite_eq_right h8] using order4096_rank_le r hr

private theorem weighted_dihedral_sum_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ HasAtMostFixedDihedralRotation N 256 E) 24576 ≤
      8014323438026917360454854445178283455265374208 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 256 E
  let Q (r : Fin 13) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ Group.rank N = r.val ∧ P N E
  have hQ (r : Fin 13) :
      gWith (Q r) 24576 ≤ gWith (fun N => Group.rank N = r.val) 4096 * dihedralWeight r.val :=
    gWith_by_restricted_kernel_le _ P 4096 24576 (dihedralWeight r.val)
      (fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h)
      (fun N hN hr => hr ▸ dihedral_fixed_kernel_le N hN)
  calc
    _ ≤ ∑ r, gWith (Q r) 24576 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro G _ ⟨N, hN, h⟩
      have hr := rank_le_of_card_two_pow N (a := 12) hN
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, h⟩
    _ ≤ ∑ r : Fin 13, weightedKernelCap r.val * dihedralWeight r.val :=
      sum_le_sum fun r _ => (hQ r).trans (Nat.mul_le_mul_right _ (weighted_kernel_cap_le _ (by omega)))
    _ ≤ _ := by decide +kernel

/-- Bound all classes of order 24576 whose Sylow two and three subgroups both fail to be normal. -/
theorem order24576_mixed_sylow_weighted_le :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24576 ≤
      8015918689942453280242970815380258368367099904 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![ExtensionOfKernelOrder 1024 (Perm (Fin 4)),
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ HasAtMostFixedDihedralRotation N 256 E]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 24576)
    (P := fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (by
      rintro G hG ⟨h2, h3⟩
      rcases order24576_mixed_sylow_cases G hG h2 h3 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at hc
  exact hc.trans ((Nat.add_le_add symmetric_sum_le weighted_dihedral_sum_le).trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.order24576_mixed_sylow_weighted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order24576_mixed_sylow_weighted_le
