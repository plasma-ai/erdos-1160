module

public import Erdos1160.DihedralSevenBoundedMoverCount
public import Erdos1160.Order13440ProperLifts
public import Erdos1160.Order13440SevenNormalizer
public import Erdos1160.Order13440SmallDegree

public section

open Equiv Subgroup

namespace Erdos1160.SeedFourteen

theorem simple_order13440_le : gWith (fun G => IsSimpleGroup G) 13440 ≤ 484638464739065067821056 := by
  refine (Higman.gWith_le_of_order_cover (fun (G : FiniteGrp.{0}) (hg : Nat.card G = 13440) (hi : IsSimpleGroup G) => ?_)).trans
    (gWith_maximal_dihedral_seven_small_action_le 13440)
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hg] at hp
    have hd := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 13440)
    omega
  exact ⟨hi,Order13440.exists_faithful_action G hg hns,
    Order13440.seven_dihedral_maximal G hg hns (Order13440.exists_small_index G hg hns)⟩

theorem nonsolvable_order13440_le :
    gWith (fun G => ¬ Group.IsSolvable G) 13440 ≤ 1936502742925953827489678974612367 :=
  nonsolvable_order13440_le_simple_add.trans ((Nat.add_le_add_right simple_order13440_le _).trans_eq (by decide))

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order13440_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order13440_le
