module

public import Erdos1160.Order12600EvenMark
public import Erdos1160.Order12600MarkedCount
public import Erdos1160.Order12600Proper
public import Erdos1160.OrderTwentyFiveActionCount
import all Erdos1160.OddExtensionFibers
import Mathlib.Data.Fin.VecNotation

@[expose] public section

open Equiv Finset

namespace Erdos1160.Order12600

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def families : Fin 6 → FiniteGrp.{0} → Prop :=
  ![Fifty,Marked 12 7 7,Marked 21 7 2,(fun G => IsSimpleGroup G ∧ Marked 28 2 2 G),ThreeHundred,Marked 42 2 1]

theorem gWith_order12600_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 12600 ≤ 280644915262898628735393722283925961 := by
  have hc := gWith_le_sum_of_cover (fun G => IsSimpleGroup G) families 12600 (by
    intro G hG hi
    let : IsSimpleGroup G := hi
    rcases class_cover G hG with h | h | h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,hi,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hc
  change gWith (fun G => IsSimpleGroup G) 12600 ≤ gWith Fifty 12600 +
    (gWith (Marked 12 7 7) 12600 + (gWith (Marked 21 7 2) 12600 + (gWith (fun G => IsSimpleGroup G ∧ Marked 28 2 2 G) 12600 +
      (gWith ThreeHundred 12600 + gWith (Marked 42 2 1) 12600)))) at hc
  have ha := OrderTwentyFiveActions.count_twelve (Marked 12 7 7) (n := 12600) (fun _ _ h => h)
  have hb := OrderTwentyFiveActions.count_twenty_one (Marked 21 7 2) (n := 12600) (fun _ _ h => h)
  have hd := even_marked_twenty_eight
  have hC := gWith_marked_three_hundred_le
  have he := OrderTwentyFiveActions.count_forty_two (Marked 42 2 1) (n := 12600) (fun _ _ h => h)
  have hf := fifty_le
  have hproper := SeedFourteen.proper_le_12600
  omega

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.gWith_order12600_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.gWith_order12600_nonsolvable_le
