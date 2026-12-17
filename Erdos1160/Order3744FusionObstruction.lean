module

public import Erdos1160.Order3744CharacterRestriction
public import Erdos1160.Order3744TraceRestriction
public import Erdos1160.PairedPrimeFusionObstruction

@[expose] public section

open Finset

namespace Erdos1160.Order3744

def rep (i : Fin 6) : R := PairedPrime.rep 13 i

/-- A putative order-3744 simple group cannot have the order-thirteen power fusion and
centralizers forced by its Sylow normalizer. -/
theorem false_of_order3744_power_fusion {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 3744) (x : G) (horder : orderOf x = 13)
    (hcent : ∀ a : R, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 13)
    (hfusion : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) : False := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.false_of_power_fusion degreeEdgeObstruction (by decide) (by decide)
    hG x horder hcent hfusion

end Erdos1160.Order3744
