module

public import Erdos1160.Order1320Sylow

import Erdos1160.Order1320CentralTwoCount
import Erdos1160.Order1320FaithfulCount
import Erdos1160.OrderOneTwentySharp
import Erdos1160.Order264SharpFor792
import all Erdos1160.OddExtensionFibers
import Mathlib.Data.Fin.VecNotation

/-!
# The group count at order 1320
-/

@[expose] public section

namespace Erdos1160

/-- At most 522,330,816 isomorphism classes of groups have order 1320. -/
theorem order1320_le : g 1320 ≤ 522330816 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P (i : Fin 4) : FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 11, HasNormalPrime 5, HasNormalPrime 2, Order1320FaithfulSylowEleven] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 1320) : ∃ i, P i G := by
    rcases order1320_sylow_eleven_cover G hG with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have h := gWith_le_sum_of_cover (fun _ => True) P 1320 (fun G hG _ => hcover G hG)
  rw [Fin.sum_univ_four] at h
  change gWith (fun _ => True) 1320 ≤ gWith (HasNormalPrime 11) 1320 + gWith (HasNormalPrime 5) 1320 +
    gWith (HasNormalPrime 2) 1320 + gWith Order1320FaithfulSylowEleven 1320 at h
  have h₁ : gWith (HasNormalPrime 11) 1320 ≤ 5760 :=
    (normal_prime_classes_le 11 120 (by decide)).trans
      (Nat.mul_le_mul_left 120 g_one_hundred_twenty_le_forty_eight)
  have h₂ : gWith (HasNormalPrime 5) 1320 ≤ 69696 :=
    (normal_prime_classes_le 5 264 (by decide)).trans
      (Nat.mul_le_mul_left 264 g_two_hundred_sixty_four_le_264)
  calc
    _ = gWith (fun _ => True) 1320 := by simp [g, gWith]
    _ ≤ _ := h
    _ ≤ 522330816 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂)
      order1320_normal_two_classes_le) order1320_faithful_classes_le

end Erdos1160

/-- info: 'Erdos1160.order1320_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1320_le
