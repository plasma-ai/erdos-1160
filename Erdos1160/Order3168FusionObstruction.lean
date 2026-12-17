module

public import Erdos1160.Order3168DegreeObstruction
public import Erdos1160.PairedPrimeFusionObstruction

@[expose] public section

namespace Erdos1160.Order3168

theorem false_of_order3168_power_fusion {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 3168) (x : G) (horder : orderOf x = 11)
    (hcent : ∀ a : ZMod 11, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 11)
    (hfusion : ∀ a b : ZMod 11, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact PairedPrime.false_of_power_fusion degreeEdgeObstruction (by decide) (by decide)
    hG x horder hcent hfusion

end Erdos1160.Order3168
