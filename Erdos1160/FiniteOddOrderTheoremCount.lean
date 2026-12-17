module

public import Erdos1160.FiniteOddNonsolvableCounts
import OddOrder.FeitThompson

/-!
# Nonsolvable classes at odd orders
-/

@[expose] public section

namespace Erdos1160

/-- The odd-order theorem makes the nonsolvable count zero at every odd order. -/
theorem gWith_nonsolvable_eq_zero_of_odd_order {n : ℕ} (ho : Odd n) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hnon⟩
    exact hnon (OddOrder.feitThompson (G := G) (hG.symm ▸ ho))
  simp [gWith, hempty]

/-- The nonsolvable odd count satisfies the finite assembler allowance at every cutoff. -/
theorem finiteNonsolvableOddCountBound (T : ℕ) : FiniteNonsolvableOddCountBound T := by
  intro n _ _ ho _
  rw [gWith_nonsolvable_eq_zero_of_odd_order ho, Nat.cast_zero]
  positivity

end Erdos1160
