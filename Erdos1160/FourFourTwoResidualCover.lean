module

public import Erdos1160.BinaryEchelonMarkedActions
public import Erdos1160.FourFourTwoNormDigits
public import Erdos1160.Order1024RankFiveElementaryThirtyTwo

/-!
# Reduced action charts for the rank-five Frattini kernel C4 by C4 by C2
-/

@[expose] public section

open Finset Subgroup GroupExtension

namespace Erdos1160

/-- The rank-five groups with the indicated Frattini subgroup. -/
def RankFiveFourFourTwoKernel (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty (frattini P ≃* FourFourTwoKernel)

private theorem cover {P : FiniteGrp.{0}} (hP : Nat.card P = 1024) (h : RankFiveFourFourTwoKernel P) :
    ∃ (m : Bool) (c : BinaryEchelonCode 6),
      RankFiveAbelianActionChart (fun i => fourFourTwoAction m (binaryEchelonMark c i)) P := by
  obtain ⟨hr,⟨u⟩⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2) := by rw [← hr]; exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨m,hm⟩ := exists_fourFourTwoAction_range hp S (S.range_inl_eq_ker_rightHom.trans hker)
  obtain ⟨c,_,hc⟩ := exists_binaryEchelonMark_of_action_range _ (fourFourTwoAction_injective m) S hm
  exact ⟨m,c,hc⟩

theorem gWith_rankFiveFourFourTwoKernel_le_sum :
    gWith RankFiveFourFourTwoKernel 1024 ≤ ∑ m : Bool, ∑ c : BinaryEchelonCode 6,
      fourFourTwoWordBudget m (binaryEchelonMark c) := by
  let F (x : Bool × BinaryEchelonCode 6) := RankFiveAbelianActionChart
    (fun i => fourFourTwoAction x.1 (binaryEchelonMark x.2 i))
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankFiveFourFourTwoKernel) (n := 1024) (by
    intro P hP hp
    obtain ⟨m,c,hc⟩ := cover hP hp
    exact ⟨(m,c),hc⟩)
  rw [Fintype.sum_prod_type] at h
  exact h.trans (sum_le_sum fun m _ => sum_le_sum fun c _ => gWith_fourFourTwoWord_le m (binaryEchelonMark c) 1024)

end Erdos1160

/-- info: 'Erdos1160.gWith_rankFiveFourFourTwoKernel_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveFourFourTwoKernel_le_sum
