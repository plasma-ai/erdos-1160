module

public import Erdos1160.JointFiniteSeedNonsolvablePermutationResidual

import Erdos1160.Order2160DegreeTenCount

/-!
# Counting the order-2160 permutation remainder
-/

public section

open Finset

namespace Erdos1160

/-- The exponent-twelve comparison follows from the remaining simple
classes at order 2520 and the nonsolvable subtotal over ten other orders. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_order2160
    (h : gWith Order2520SimpleWithoutIndexSeven 2520 +
      (∑ n ∈ finiteSeedTwelveNonsolvableNonPermutationOrders,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 167005836374612848569) : FiniteCumulative 13 := by
  have hsub : classesWith HasOrder2160PermutationResidual 2160 ⊆
      classesWith (fun G => solvableRadical G = ⊥) 2160 := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    exact ⟨G, ⟨hG, hP.1⟩, rfl⟩
  have h2160 : gWith HasOrder2160PermutationResidual 2160 ≤ 8991025766553600000 :=
    (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans gWith_order2160_radical_free_le
  exact finiteCumulative_thirteen_of_nonsolvable_permutation_residual (by omega)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order2160' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_order2160
