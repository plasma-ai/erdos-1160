module

public import Erdos1160.SeedFourteenElevenThreeCatalogue
public import Erdos1160.Order11232Simple

public section

namespace Erdos1160.SeedFourteen

theorem gWith_order11232_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11232 = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) 11232).ncard = 0
  have he : classesWith (fun G => IsSimpleGroup G) 11232 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
    let : IsSimpleGroup G := hi
    exact Order11232.false_of_simple_order11232 G hG
  rw [he, Set.ncard_empty]

theorem nonsolvable_orders_11088_and_11232_le :
    gWith (fun G => ¬ Group.IsSolvable G) 11088 ≤ 6197846977576 ∧
    gWith (fun G => ¬ Group.IsSolvable G) 11232 ≤ 358850853253560059612832 := by
  exact ⟨nonsolvable_catalogue_11088, by
    simpa only [gWith_order11232_simple_eq_zero, zero_add] using nonsolvable_catalogue_11232⟩

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_orders_11088_and_11232_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_orders_11088_and_11232_le
