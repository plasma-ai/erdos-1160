module

public import Erdos1160.Order1536FixedFreeDihedralCount
public import Erdos1160.Order1536RankFourFixedFreeCount

/-!
# The order-1536 count with fixed-point-free dihedral rotation
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The dihedral branch whose rotation fixes only the identity contributes
fewer than ten trillion groups of order 1536. -/
theorem gWith_order1536_fixed_free_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ HasExactFixedDihedralRotation N 1 E)
      1536 ≤ 9896335953166 :=
  gWith_order1536_fixed_free_dihedral_le_of_rank_four_bound gWith_rank_four_fixed_free_dihedral_core1536_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_fixed_free_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_fixed_free_dihedral_le
