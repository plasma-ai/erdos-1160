module

public import Erdos1160.SeedThirteenFullAffineCounts
public import Erdos1160.SeedThirteenProperLiftRows1
public import Erdos1160.SeedThirteenProperLiftRows3
public import Erdos1160.SeedThirteenProperLiftRows5

public section

namespace Erdos1160.SeedThirteen

theorem gWith_order4896_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 4896 ≤ 1265044526167552 :=
  proper_lifts_4896.trans (Nat.add_le_add_right radical_free_order4896_le _)

theorem gWith_order5952_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 5952 ≤ 9364762497484800 :=
  proper_lifts_5952.trans (Nat.add_le_add_right radical_free_order5952_le _)

theorem gWith_order6840_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 6840 ≤ 7113748664442000 :=
  proper_lifts_6840.trans (Nat.add_le_add_right radical_free_order6840_le _)

end Erdos1160.SeedThirteen
