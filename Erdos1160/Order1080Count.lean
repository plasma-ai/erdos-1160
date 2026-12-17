module

public import Erdos1160.Definitions

import Erdos1160.Order1080DegreeTen
import Erdos1160.Order1080RadicalFree
import Erdos1160.Order1080SolvableNormalCount

/-! # The group count at order 1080 -/

@[expose] public section

namespace Erdos1160

/-- At most 5,038,478,449,896 isomorphism classes have order 1080. -/
theorem g_order1080_le : g 1080 ≤ 5038478449896 := by
  let A := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G,
    N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) 1080
  let B := classesWith HasOrder1080DegreeTenChart 1080
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1080} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · have hrad (N : Subgroup G) (hN : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
        by_contra hn
        exact h ⟨N, hN, hn, hs⟩
      exact Or.inr ⟨G, ⟨hG, order1080_radical_free_degree_ten hG hrad⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_order1080_nontrivial_solvable_normal_le
      gWith_order1080_degree_ten_chart_le

end Erdos1160

/-- info: 'Erdos1160.g_order1080_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1080_le
