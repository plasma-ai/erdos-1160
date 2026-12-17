module

public import Erdos1160.OrderSixtyFourHigmanPlaneCheck
public import Erdos1160.OrderSixtyFourHigmanPlaneData

import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset

/-- Decode the source matrix and scalar representative of the first move. -/
def firstPlaneMove (q : PlaneMask) : ℕ × Fin 6 :=
  let w := scalarWitness q
  (w % 65536, Fin.ofNat 6 (w >>> 16))

/-- Decode the matrix, output basis, and plane representative of the second move. -/
def secondPlaneMove (i : Fin 6) (q : PlaneMask) : ℕ × Fin 54 × Fin 6 :=
  let w := planeWitness i q
  (w % 65536, Fin.ofNat 54 ((w >>> 16) % 64), Fin.ofNat 6 (w >>> 22))

private def planeBlockMask (b : Fin 16) (q : Fin 64) : PlaneMask :=
  ⟨64 * b.val + q.val, by omega⟩

private theorem exists_planeBlockMask (q : PlaneMask) :
    ∃ (b : Fin 16) (x : Fin 64), planeBlockMask b x = q := by
  refine ⟨⟨q.val / 64, by omega⟩, ⟨q.val % 64, by omega⟩, ?_⟩
  apply Fin.ext
  show 64 * (q.val / 64) + q.val % 64 = q.val
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane_first_blocks (b : Fin 16) : ∀ q : Fin 64,
    packedPlaneFirstCheck scalarRepresentative firstPlaneMove (planeBlockMask b q) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem plane_second_blocks (i : Fin 6) (b : Fin 16) : ∀ q : Fin 64,
    packedPlaneSecondCheck scalarRepresentative planeRepresentative secondPlaneMove i
      (planeBlockMask b q) := by
  fin_cases i <;> fin_cases b <;> decide +kernel

open Classical in
/-- The Higman groups with quotient dimension four and square dimension two
give at most fifty-four classes of groups of order sixty-four. -/
theorem order_sixty_four_four_two_classes_le_fifty_four :
    #((spanning 4 2).image (hclass 4 2)) ≤ 54 := by
  apply plane_classes_le_of_checks scalarRepresentative planeRepresentative firstPlaneMove secondPlaneMove
  · intro q
    obtain ⟨b, x, rfl⟩ := exists_planeBlockMask q
    exact planeFirstCheck_of_packed (plane_first_blocks b x)
  · intro i q
    obtain ⟨b, x, rfl⟩ := exists_planeBlockMask q
    exact planeSecondCheck_of_packed (plane_second_blocks i b x)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order_sixty_four_four_two_classes_le_fifty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order_sixty_four_four_two_classes_le_fifty_four
