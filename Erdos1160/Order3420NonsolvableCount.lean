module

public import Erdos1160.Order3420MarkedImage
public import Erdos1160.Order3420NonfaithfulSylow

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalPrimeActionDivisors
import Erdos1160.OrderOneHundredEighty

/-!
# The order-3420 class count from its Sylow nineteen action
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Count the normal Sylow nineteen classes and the faithful marked actions. -/
theorem g_order3420_le : g 3420 ≤ 711374856199236 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 19, HasFaithfulOrder3420SylowAction]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) F (n := 3420) (by
    intro G hG _
    rcases order3420_normal_nineteen_or_faithful_sylow G hG with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩)
  have hnormal : gWith (HasNormalPrime 19) 3420 ≤ 7236 :=
    (normal_prime_classes_le_of_actions_le 19 180 36 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left 36 g_one_hundred_eighty_le)
  have hall := Nat.add_le_add hnormal faithful_order3420_classes_le
  rw [Fin.sum_univ_two] at hcover
  have heq : gWith (fun _ => True) 3420 = g 3420 := by simp [gWith, g]
  rw [heq] at hcover
  exact hcover.trans hall

/-- The nonsolvable classes form a subset of the counted order-3420 classes. -/
theorem gWith_order3420_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3420 ≤ 711374856199236 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 3420)).trans g_order3420_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order3420_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3420_nonsolvable_le
