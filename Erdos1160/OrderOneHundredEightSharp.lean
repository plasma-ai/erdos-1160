module

public import Erdos1160.FourActionChartFromGenerators
public import Erdos1160.OrderOneHundredEightNonnormalSharp
public import Erdos1160.TernarySylowTwoFourActionCovers
public import Erdos1160.TernaryThreeFourActions

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- There are at most 99 isomorphism classes of groups of order 108. -/
theorem g_one_hundred_eight_le_99 : g 108 ≤ 99 := by
  have hnormal : gWith HasNormalOrderTwentySeven 108 ≤ 65 := by
    apply gWith_normal_order_twenty_seven_le_sixty_five
    · obtain ⟨T, hT⟩ := exists_sylow_two_ternary_plane_subgroup_four_action_covers
      exact ⟨T, fun U => ⟨cyclic_four_action_chart_of_generators (hT U).1,
        klein_four_action_chart_of_generators (hT U).2⟩⟩
    · obtain ⟨T, ⟨a, ha⟩, hb⟩ := exists_ternary_three_sylow_four_action_reps
      refine ⟨T, ⟨a, fun φ => ?_⟩, hb⟩
      obtain ⟨i, s, hs⟩ := ha φ
      exact ⟨i, s, 1, hs⟩
  have hinv : ∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) →
      HasNormalOrderTwentySeven G → HasNormalOrderTwentySeven H := by
    rintro _ _ ⟨e⟩ ⟨N, hN, hcard⟩
    exact ⟨N.map e.toMonoidHom, hN.map e.toMonoidHom e.surjective,
      (Nat.card_congr (e.subgroupMap N).symm.toEquiv).trans hcard⟩
  rw [g_eq_gWith_add_gWith HasNormalOrderTwentySeven hinv]
  exact Nat.add_le_add hnormal gWith_order_one_hundred_eight_nonnormal_three_le_thirty_four

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_eight_le_99' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_eight_le_99
