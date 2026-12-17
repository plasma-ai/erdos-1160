module

public import Erdos1160.Definitions

import Erdos1160.Order1600NormalOddCounts
import Erdos1160.Order1600SylowCore

/-!
# An upper bound for the number of groups of order 1600
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 2,293,624,385,024 isomorphism classes of groups of order 1600. -/
theorem g_order1600_le : g 1600 ≤ 2293624385024 := by
  let A := classesWith (HasNormalPrime 5) 1600
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 1600
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1600} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hn, h | h⟩ := order1600_normal_five_or_twenty_five hG
    · exact Or.inl ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
  have hA : A.ncard ≤ 111848960 := order1600_normal_five_le
  have hB : B.ncard ≤ 2293512536064 := order1600_normal_twenty_five_le
  have hAB := Set.ncard_union_le A B
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    (by omega)

theorem g_order1600_le_two_pow42 : g 1600 ≤ 2 ^ 42 :=
  g_order1600_le.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_order1600_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1600_le
