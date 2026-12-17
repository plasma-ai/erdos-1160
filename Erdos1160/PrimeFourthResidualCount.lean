module

public import Erdos1160.PrimeFourthCoreNormality
public import Erdos1160.PrimeFourthNormalHallResidualCount

/-!
# The residual group count at a fourth power odd part
-/

@[expose] public section

namespace Erdos1160

/-- At odd part `p ^ 4`, the classes outside the normal odd Hall and
normal Sylow two families use the same per-order allowance as prime cubes. -/
theorem mul_prime_fourth_residual_order_count_le {M C a p m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 2 ^ a * p ^ 4 < 2 ^ m) :
    L * 2 ^ m * gWith (fun G => ¬ HasNormalSolvable (p ^ 4) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (p ^ 4) G) (2 ^ a * p ^ 4) ≤ g (2 ^ m) := by
  have hcount : gWith (fun G => ¬ HasNormalSolvable (p ^ 4) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (p ^ 4) G) (2 ^ a * p ^ 4) ≤
      gWith (PrimeFourthNormalHallResidual p) (2 ^ a * p ^ 4) := by
    let : Fact p.Prime := ⟨hp⟩
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hodd, htwo⟩
    let P : Sylow 2 G := Classical.choice inferInstance
    obtain ⟨S, hS⟩ := exists_normal_sylow_of_prime_fourth_core_quotient P hp5 hG
    exact ⟨hG, hodd, htwo, P, S, hS⟩
  exact mul_prime_fourth_order_count_le hpower hm hM hbudget hp5 hn
    (hcount.trans (gWith_prime_fourth_normal_hall_residual_le a p hp hp5))

end Erdos1160

/-- info: 'Erdos1160.mul_prime_fourth_residual_order_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_prime_fourth_residual_order_count_le
