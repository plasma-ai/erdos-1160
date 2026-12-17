module

public import Erdos1160.OrderOneThousandEightSylow

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderOneThousandEightCounts
import Mathlib.Data.Fin.VecNotation

/-!
# Reduction of the order-1008 count to faithful Sylow actions
-/

@[expose] public section

namespace Erdos1160

/-- The remaining Sylow seven action is faithful on thirty-six points. -/
def HasFaithfulThirtySixSylowSeven (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 7 G) = 36 ∧ (MulAction.toPermHom G (Sylow 7 G)).ker = ⊥

/-- The five normal subgroup families contribute at most 411,711,424 classes. -/
theorem g_one_thousand_eight_le_of_faithful_sylow_count {B : ℕ}
    (hB : gWith HasFaithfulThirtySixSylowSeven 1008 ≤ B) : g 1008 ≤ 411711424 + B := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  let C (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4
  let F : Fin 6 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 7, HasNormalThree, A, HasNormalPrime 2, C, HasFaithfulThirtySixSylowSeven]
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 1008 → True → ∃ i, F i G := by
    intro G hG _
    rcases order_one_thousand_eight_sylow_seven_cases G hG with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  have hg : g 1008 = gWith (fun _ => True) 1008 := by simp [g, gWith]
  have hsum : g 1008 ≤
      gWith (HasNormalPrime 7) 1008 + gWith HasNormalThree 1008 + gWith A 1008 +
        gWith (HasNormalPrime 2) 1008 + gWith C 1008 + gWith HasFaithfulThirtySixSylowSeven 1008 := by
    rw [hg]
    simpa [F, Fin.sum_univ_succ, add_assoc] using Higman.gWith_le_sum_of_order_cover F hcover
  have h73 := Nat.add_le_add normal_seven_order_one_thousand_eight_le normal_three_order_one_thousand_eight_le
  have h9 := Nat.add_le_add h73 normal_nine_order_one_thousand_eight_le
  have h2 := Nat.add_le_add h9 normal_two_order_one_thousand_eight_le
  have h4 := Nat.add_le_add h2 normal_four_order_one_thousand_eight_le
  exact hsum.trans (Nat.add_le_add h4 hB)

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_eight_le_of_faithful_sylow_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_eight_le_of_faithful_sylow_count
