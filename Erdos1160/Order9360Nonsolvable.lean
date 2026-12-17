module

public import Erdos1160.Order9360SylowMover
import all Erdos1160.SeedFourteenThirteenPairCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSmallSocleRows

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

theorem nonsolvable_order9360_le :
    gWith (fun G => ¬ Group.IsSolvable G) 9360 ≤ 167261091119613340644360584577 := by
  let S : Finset ℕ := {60, 360, 720, 1560, 3120, 4680}
  have h := thirteen_socle_cost (fuel := 8) (by decide : 0 < 9360) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show singleSocleLiftCharge S 9360 8 thirteenAut thirteenCap = 7578075400596569907780505985 by decide +kernel] at h
  exact h.trans (Nat.add_le_add_right gWith_order9360_simple_le _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order9360_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order9360_le
