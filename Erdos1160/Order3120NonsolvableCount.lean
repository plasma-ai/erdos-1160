module

public import Erdos1160.Order3120NonsolvableReduction
public import Erdos1160.Order3120PowerFusion
public import Erdos1160.Order3120CharacterObstruction

/-!
# Nonsolvable groups of order 3120
-/

@[expose] public section

namespace Erdos1160

/-- All nonsolvable groups of order 3120 arise through radical quotients of order
sixty or 120. -/
theorem gWith_order3120_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3120 ≤ 4154880 := by
  apply gWith_order3120_nonsolvable_le_of_no_simple
  intro G hG hn hs
  let : IsSimpleGroup G := hs
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨x, hx, hc, hf⟩ := Order3120.exists_generator_with_sixfold_fusion G hG hn
  exact Order3120.false_of_sixfold_fusion hG x hx hc hf

end Erdos1160

/--
info: 'Erdos1160.gWith_order3120_nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3120_nonsolvable_le
