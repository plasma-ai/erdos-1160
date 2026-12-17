module

public import Erdos1160.BinaryInvolutionSum
public import Erdos1160.Order1536SymmetricFour

/-!
# The symmetric quotient bound with a sharper Frattini involution count
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 691,740,606,464 classes of order 1536 with a
symmetric group on four points as quotient and a kernel of order 64. -/
theorem gWith_order1536_symmetric_four_le_sharp :
    gWith (fun G => ∃ f : G →* Equiv.Perm (Fin 4),
      Function.Surjective f ∧ Nat.card f.ker = 64) 1536 ≤ 691740606464 := by
  apply gWith_symmetric_four_kernel_sixty_four_le_of_rank_budget
    (fun d => binaryInvolutionSum d * 2 ^ (d * (6 - d)))
  · intro N hN
    exact card_mulAut_frattini_involutive_le_involutionSum N
      (IsPGroup.of_card (n := 6) hN) hN
  · decide +kernel

/-- info: 'Erdos1160.gWith_order1536_symmetric_four_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order1536_symmetric_four_le_sharp

end Erdos1160
