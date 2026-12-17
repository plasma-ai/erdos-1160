module

public import Erdos1160.Order4960And6072SimpleCount
public import Erdos1160.SeedThirteenFullSimpleRows
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

/-- All nonsolvable groups of order 4960 occur in the simple Sylow action count. -/
theorem gWith_order4960_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 4960 ≤ 191898783962510625 :=
  (Higman.gWith_le_of_order_cover SeedThirteen.isSimpleGroup_of_order4960_nonsolvable).trans
    gWith_order4960_simple_le

/-- All nonsolvable groups of order 6072 occur in the simple Sylow action count. -/
theorem gWith_order6072_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 6072 ≤ 316234143225 :=
  (Higman.gWith_le_of_order_cover SeedThirteen.isSimpleGroup_of_order6072_nonsolvable).trans
    gWith_order6072_simple_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order4960_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order4960_nonsolvable_le

/-- info: 'Erdos1160.gWith_order6072_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order6072_nonsolvable_le
