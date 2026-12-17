module

public import Erdos1160.Order15120LineIncidence
public import Erdos1160.Order15120OrbitSupport
public import Erdos1160.SeedFourteenLargerSimpleFactorRows
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.HigmanThirdLayerRankOneUnion

public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order15120

theorem small_action (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120) : SmallAction G := by
  rcases small_or_remaining G hG with h | ⟨_, hs, hc, _⟩
  · exact h
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2160) hG (by decide)).1
  obtain ⟨L, D, E, hL, hLC, hDN, hEN, hDC, hEC, hgen, hLD, hD, hE⟩ := matched_lines G hG hs hc P
  exact (no_three_line_orbit_support (X := Sylow 7 G) P.toSubgroup L D E hc hP
    (card_fixedPoints_sylow_self P) hL hLC hDN hEN hDC hEC hgen hLD hD hE).elim

theorem simple_le : gWith (fun G => IsSimpleGroup G) 15120 ≤ 4953615037989573023204058327525120 := by
  refine (Higman.gWith_le_of_order_cover ?_).trans small_action_count
  intro G hG hs
  exact ⟨hs, @small_action G hs hG⟩

end Erdos1160.Order15120

namespace Erdos1160.SeedFourteen

theorem nonsolvable_le_15120 : gWith (fun G => ¬ Group.IsSolvable G) 15120 ≤
    46419226857692213191260897909064477 := by
  exact nonsolvable_larger_socle_catalogue_15120.trans
    ((Nat.add_le_add_right Order15120.simple_le _).trans_eq (by decide +kernel))

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.Order15120.simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order15120.simple_le

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_le_15120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_le_15120
