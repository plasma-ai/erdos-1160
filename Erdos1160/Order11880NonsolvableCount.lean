module

public import Erdos1160.OrderElevenThreeSocleCounts
public import Erdos1160.Order11880ElevenSquareColumn
public import Erdos1160.Order11880EdgeSquares
public import Erdos1160.PairedPrimeInvolutionMoment
import all Erdos1160.SeedFourteenSmallSylowActionCaps

@[expose] public section

namespace Erdos1160.SeedFourteen

theorem false_of_simple_order_11880 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11880) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨x,t,hx,ht,hcent,hf,hcoeff⟩ := exists_order11880_eleven_square_column G hG hns
  obtain ⟨g, he⟩ := PairedPrime.exists_degreeGraph_classSquare (p := 11) (k := 5) (n := 11880)
    (v := 11) (by decide) (by decide) hG hns x t hx ht hcent hf hcoeff
  exact false_of_order11880_edge_squares g _ (hG ▸ (Subgroup.centralizer ({t} : Set G)).card_subgroup_dvd_card) he

theorem nonsolvable_order11880_le :
    gWith (fun G => ¬ Group.IsSolvable G) 11880 ≤ 19377031101386768 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 11880 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_simple_order_11880 G hG
      (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide)))
  have hz : gWith (fun G => IsSimpleGroup G) 11880 = 0 := by simp [gWith, he]
  simpa only [hz, zero_add] using nonsolvable_order11880_le_simple_add

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order11880_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order11880_le
