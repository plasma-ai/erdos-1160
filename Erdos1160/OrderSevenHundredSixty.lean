module

public import Erdos1160.Definitions

import Erdos1160.NormalPrime
import Erdos1160.OrderEight
import Erdos1160.OrderSevenHundredSixtySylow
import Erdos1160.OrderThreeHundredEightySylow
import Erdos1160.PrimeCofactor

/-!
# Groups of order seven hundred sixty

Every group has a normal subgroup of order nineteen, so the
normal-prime count applies over its quotient of order 40.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 1600 group classes at order 760. -/
theorem g_seven_hundred_sixty_le : g 760 ≤ 1600 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 760} ⊆
      classesWith (HasNormalPrime 19) 760 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, order760_has_normal_nineteen order380_has_normal_nineteen hG⟩, rfl⟩
  have h40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  calc
    _ ≤ gWith (HasNormalPrime 19) 760 :=
      Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ 40 * g 40 := normal_prime_classes_le 19 40 (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ h40

end Erdos1160

/-- info: 'Erdos1160.g_seven_hundred_sixty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_sixty_le
