module

public import Erdos1160.Order7200DegreeSixteenCount
public import Erdos1160.Order7200DegreeBound

public section

open Equiv

namespace Erdos1160.SeedThirteen

theorem gWith_order7200_simple_le :
    gWith (fun G => IsSimpleGroup G) 7200 ≤ 25141503019537458118656 := by
  apply gWith_order7200_simple_le_of_embedding
  intro G hi hG
  obtain ⟨d, hd, hfaith⟩ := @action_degrees_of_simple_order7200_le_sixteen G hi hG
  apply exists_embedding_perm_of_le (d := d) _ hfaith
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order7200_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order7200_simple_le
