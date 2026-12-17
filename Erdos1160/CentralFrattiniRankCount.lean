module

public import Erdos1160.ClassTwoKernelRankCount
public import Erdos1160.FrattiniQuotientStructure
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.NormalSylowTwoCentralSquareComposition
import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Two-groups with central Frattini subgroup

The three square bounds distinguish whether the third exponent-two layer
has order one, two, or at least four. Their sum gives a count at each rank.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The sum of the three central Frattini bounds at rank `d` and order `2 ^ a`. -/
def centralFrattiniRankBound (a d : ℕ) : ℕ :=
  Higman.classTwoKernelRankBound d (a - d) +
    (d + 1) * 2 ^ (d + (d + 1).choose 2 * (a - d - 2)) +
    ∑ i : Fin (a - d - 1), 2 ^ (a - d - 1) *
      2 ^ ((d + d.choose 2) * (a - d - (i.val + 2)))

/-- Count groups of rank `d` and order `2 ^ a` with central Frattini subgroup. -/
theorem central_frattini_rank_classes_le (a d : ℕ) (hd : d ≤ a) :
    gWith (fun P => Group.rank P = d ∧ frattini P ≤ center P) (2 ^ a) ≤
      centralFrattiniRankBound a d := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun P => Higman.HasCentralElementarySquares P ∧ Group.rank P = d,
      fun P => Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder 1 P,
      fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a)
    (P := fun P => Group.rank P = d ∧ frattini P ≤ center P) (by
      rintro P hP ⟨hdP, hΦ⟩
      let K := exponentTwoLayer (⊤ : Subgroup P)
      have hp : IsPGroup 2 P := IsPGroup.of_card hP
      have hcent : K ≤ center P := by
        change exponentTwoLayer (⊤ : Subgroup P) ≤ center P
        rw [exponentTwoLayer_top_eq_frattini hp]
        exact hΦ
      have hdvd : Nat.card (exponentTwoLayer K) ∣ 2 ^ a := by
        rw [← hP]
        exact card_subgroup_dvd_card (exponentTwoLayer K)
      obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      rcases s with _ | s
      · exact ⟨0, hasCentralElementarySquares_of_central_layer_card_one P hcent hs, hdP⟩
      rcases s with _ | s
      · exact ⟨1, hdP, hcent, hs⟩
      · have hfour : 4 ≤ Nat.card (exponentTwoLayer K) := hs ▸
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ s + 2 by omega)
        exact ⟨2, ⟨hcent, hfour⟩, hdP⟩)
  have h₀ : gWith (F 0) (2 ^ a) ≤ Higman.classTwoKernelRankBound d (a - d) := by
    change gWith (fun P => Higman.HasCentralElementarySquares P ∧ Group.rank P = d) (2 ^ a) ≤ _
    simpa only [Nat.add_sub_of_le hd] using Higman.central_elementary_square_count_rank_le d (a - d)
  have h₁ : gWith (F 1) (2 ^ a) ≤ (d + 1) * 2 ^ (d + (d + 1).choose 2 * (a - d - 2)) := by
    change gWith (fun P => Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder 1 P) (2 ^ a) ≤ _
    simpa only [Nat.add_sub_of_le hd] using rank_centralSquares_thirdLayerTwo_classes_le d (a - d)
  have h₂ : gWith (F 2) (2 ^ a) ≤ centralSquareRankBound d (a - d) := by
    change gWith (fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d) (2 ^ a) ≤ _
    simpa only [Nat.add_sub_of_le hd] using centralSquareRankBound_valid d (a - d)
  rw [Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂) |>.trans_eq (Nat.add_assoc _ _ _).symm)

set_option maxRecDepth 2048 in
/-- The rank-seven central Frattini class bound at order 1024. -/
theorem order1024_rank_seven_central_frattini_classes_le :
    gWith (fun P => Group.rank P = 7 ∧ frattini P ≤ center P) 1024 ≤ 10367457184625 :=
  (central_frattini_rank_classes_le 10 7 (by decide)).trans_eq (by decide +kernel)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
/-- At most 9,902,014,432,618,568 classes of order 1024 have central Frattini subgroup. -/
theorem order1024_central_frattini_classes_le :
    gWith (fun P => frattini P ≤ center P) 1024 ≤ 9902014432618568 := by
  let Q (d : Fin 11) (P : FiniteGrp.{0}) := Group.rank P = d.val ∧ frattini P ≤ center P
  have h := Higman.gWith_le_sum_of_order_cover Q (n := 1024)
    (P := fun P => frattini P ≤ center P) (by
      intro P hP hΦ
      have hr := rank_le_of_card_two_pow P (a := 10) hP
      exact ⟨⟨Group.rank P, by omega⟩, rfl, hΦ⟩)
  calc
    _ ≤ ∑ d : Fin 11, gWith (Q d) 1024 := h
    _ ≤ ∑ d : Fin 11, centralFrattiniRankBound 10 d.val :=
      sum_le_sum fun d _ => central_frattini_rank_classes_le 10 d.val (by omega)
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order1024_central_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_central_frattini_classes_le
