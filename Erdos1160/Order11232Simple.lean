module

public import Erdos1160.Order11232CharacterRows
public import Erdos1160.Order11232ColumnArithmetic
public import Erdos1160.Order11232PowerFusion

public section

namespace Erdos1160.Order11232

/-- The order-thirteen character columns exclude a simple group of order 11232. -/
theorem false_of_simple_order11232 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11232) : False := by
  classical
  have hn : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    exact (by decide : 11232 ≠ 2) (((Nat.dvd_prime hp).mp (by decide : 2 ∣ 11232)).resolve_left (by decide)).symm
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨x,hx,hC,hfusion⟩ := exists_generator_with_sixfold_fusion G hG hn
  obtain ⟨w,u,he,hd,hmod,hpar,hww,huu,hdw,hdu⟩ := character_rows hG hn x hx hC hfusion
  exact false_of_columns Irr.one Irr.degreeNat w u he hd hmod hpar hww huu hdw hdu

end Erdos1160.Order11232

/-- info: 'Erdos1160.Order11232.false_of_simple_order11232' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order11232.false_of_simple_order11232
