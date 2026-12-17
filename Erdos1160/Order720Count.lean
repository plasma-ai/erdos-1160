module

public import Erdos1160.Order720CountOfSimple
public import Erdos1160.Order720SimpleChart

/-!
# Groups of order 720
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 787,944,177 isomorphism classes of groups of order 720. -/
theorem g_order720_le : g 720 ≤ 787944177 := by
  apply g_order720_le_of_simple_cap 14666400
  have hcover : classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 720 ⊆
      classesWith HasOrder720DegreeTenChart 720 := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    exact ⟨G, ⟨hG, simple_order720_degree_ten_chart G hG⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    gWith_order720_degree_ten_chart_le

end Erdos1160

/-- info: 'Erdos1160.g_order720_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order720_le
