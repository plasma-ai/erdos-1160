module

public import Erdos1160.ClassTwoKernelRankCount
public import Erdos1160.FrattiniQuotientStructure
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.NormalSylowTwoCentralSquareComposition
import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Order-256 groups with central Frattini subgroup

The central square bounds cover each fixed rank.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The three central square bounds, evaluated at a fixed generator rank. -/
def order256CentralFrattiniRankBound (d : ℕ) : ℕ :=
  Higman.classTwoKernelRankBound d (8 - d) +
    (d + 1) * 2 ^ (d + (d + 1).choose 2 * (8 - d - 2)) +
    ∑ i : Fin (8 - d - 1), 2 ^ (8 - d - 1) *
      2 ^ ((d + d.choose 2) * (8 - d - (i.val + 2)))

/-- An upper bound on the number of order-256 groups of prescribed rank
with central Frattini subgroup. -/
theorem order256_central_frattini_rank_classes_le (d : ℕ) (hd : d ≤ 8) :
    gWith (fun P => Group.rank P = d ∧ frattini P ≤ center P) 256 ≤
      order256CentralFrattiniRankBound d := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun P => Higman.HasCentralElementarySquares P ∧ Group.rank P = d,
      fun P => Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder 1 P,
      fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 256)
    (P := fun P => Group.rank P = d ∧ frattini P ≤ center P) (by
      rintro P hP ⟨hdP, hΦ⟩
      let K := exponentTwoLayer (⊤ : Subgroup P)
      have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
      have hcent : K ≤ center P := by
        change exponentTwoLayer (⊤ : Subgroup P) ≤ center P
        rw [exponentTwoLayer_top_eq_frattini hp]
        exact hΦ
      have hdvd : Nat.card (exponentTwoLayer K) ∣ 2 ^ 8 := by
        have hcard : Nat.card P = 2 ^ 8 := hP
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
  have h₀ : gWith (F 0) 256 ≤ Higman.classTwoKernelRankBound d (8 - d) := by
    change gWith (fun P => Higman.HasCentralElementarySquares P ∧ Group.rank P = d) (2 ^ 8) ≤ _
    simpa only [Nat.add_sub_of_le hd] using Higman.central_elementary_square_count_rank_le d (8 - d)
  have h₁ : gWith (F 1) 256 ≤ (d + 1) * 2 ^ (d + (d + 1).choose 2 * (8 - d - 2)) := by
    change gWith (fun P => Group.rank P = d ∧ HasCentralSquaresOfThirdLayerOrder 1 P) (2 ^ 8) ≤ _
    simpa only [Nat.add_sub_of_le hd] using rank_centralSquares_thirdLayerTwo_classes_le d (8 - d)
  have h₂ : gWith (F 2) 256 ≤ centralSquareRankBound d (8 - d) := by
    change gWith (fun P => HasLargeCentralSquareImage P ∧ Group.rank P = d) (2 ^ 8) ≤ _
    simpa only [Nat.add_sub_of_le hd] using centralSquareRankBound_valid d (8 - d)
  rw [Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂) |>.trans_eq (Nat.add_assoc _ _ _).symm)

end Erdos1160
