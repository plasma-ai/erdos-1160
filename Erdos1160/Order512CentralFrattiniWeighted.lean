module

public import Erdos1160.Order1536NoncentralFrattiniReduction
import Erdos1160.FrattiniQuotientStructure
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.NormalSylowTwoCentralSquareComposition
import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Order-512 kernels with central Frattini subgroup

The same central square counts apply to binary characters on the complement.
This uses a weight of two to the generator rank.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The three central square bounds, evaluated at a fixed generator rank. -/
def order512CentralFrattiniRankBound (d : ℕ) : ℕ :=
  Higman.classTwoKernelRankBound d (9 - d) +
    (d + 1) * 2 ^ (d + (d + 1).choose 2 * (9 - d - 2)) +
    ∑ i : Fin (9 - d - 1), 2 ^ (9 - d - 1) *
      2 ^ ((d + d.choose 2) * (9 - d - (i.val + 2)))

/-- An upper bound on the number of order-512 groups of prescribed rank
with central Frattini subgroup. -/
theorem order512_central_frattini_rank_classes_le (d : ℕ) (hd : d ≤ 9) :
    gWith (fun P => Group.rank P = d ∧ frattini P ≤ center P) 512 ≤
      order512CentralFrattiniRankBound d := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun P => Higman.HasCentralElementarySquares P ∧ Group.rank P = d,
      fun P => Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder 1 P,
      fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512)
    (P := fun P => Group.rank P = d ∧ frattini P ≤ center P) (by
      rintro P hP ⟨hdP, hΦ⟩
      let K := exponentTwoLayer (⊤ : Subgroup P)
      have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
      have hcent : K ≤ center P := by
        change exponentTwoLayer (⊤ : Subgroup P) ≤ center P
        rw [exponentTwoLayer_top_eq_frattini hp]
        exact hΦ
      have hdvd : Nat.card (exponentTwoLayer K) ∣ 2 ^ 9 := by
        have hcard : Nat.card P = 2 ^ 9 := hP
        rw [← hcard]
        exact card_subgroup_dvd_card (exponentTwoLayer K)
      obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      rcases s with _ | s
      · exact ⟨0, hasCentralElementarySquares_of_central_layer_card_one P hcent hs, hdP⟩
      rcases s with _ | s
      · exact ⟨1, hdP, hcent, hs⟩
      · have hfour : 4 ≤ Nat.card (exponentTwoLayer K) := hs ▸
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ s + 2 by omega)
        exact ⟨2, ⟨hcent, hfour⟩, hdP⟩)
  have h₀ : gWith (F 0) 512 ≤ Higman.classTwoKernelRankBound d (9 - d) := by
    change gWith (fun P => Higman.HasCentralElementarySquares P ∧ Group.rank P = d) (2 ^ 9) ≤ _
    simpa only [Nat.add_sub_of_le hd] using Higman.central_elementary_square_count_rank_le d (9 - d)
  have h₁ : gWith (F 1) 512 ≤ (d + 1) * 2 ^ (d + (d + 1).choose 2 * (9 - d - 2)) := by
    change gWith (fun P => Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder 1 P) (2 ^ 9) ≤ _
    simpa only [Nat.add_sub_of_le hd] using rank_centralSquares_thirdLayerTwo_classes_le d (9 - d)
  have h₂ : gWith (F 2) 512 ≤ centralSquareRankBound d (9 - d) := by
    change gWith (fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d) (2 ^ 9) ≤ _
    simpa only [Nat.add_sub_of_le hd] using centralSquareRankBound_valid d (9 - d)
  rw [Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂) |>.trans_eq (Nat.add_assoc _ _ _).symm)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
/-- All central Frattini groups of order 512 contribute a fixed binary
character allowance. -/
theorem order512_central_frattini_rank_weighted_sum_le :
    ∑ d : Fin 10, 2 ^ d.val * gWith (fun P => Group.rank P = d.val ∧ frattini P ≤ center P) 512 ≤
      13642675392849 := by
  calc
    _ ≤ ∑ d : Fin 10, 2 ^ d.val * order512CentralFrattiniRankBound d.val :=
      sum_le_sum fun d _ => Nat.mul_le_mul_left _ (order512_central_frattini_rank_classes_le _ (by omega))
    _ ≤ _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order512_central_frattini_rank_weighted_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_central_frattini_rank_weighted_sum_le
