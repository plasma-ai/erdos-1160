module

public import Erdos1160.Order7488CharacterColumns
public import Erdos1160.Order7488SylowThirteen
public import Erdos1160.Order3744Solvable
import all Erdos1160.SeedThirteenInverseFusionRows

/-!
# Solvability at order 7488
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every group of order 7488 is solvable. -/
theorem isSolvable_of_order7488 (G : FiniteGrp.{0}) (hG : Nat.card G = 7488) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := 7488) ?_ G hG
  intro H hd hs
  let : IsSimpleGroup H := hs
  by_contra hn
  by_cases he : Nat.card H = 7488
  · let : Fintype H := Fintype.ofFinite H
    obtain ⟨x, hx, hcent, hfusion⟩ := exists_order7488_quartic_fusion H he hn
    exact false_of_order7488_quartic_fusion he x hx hcent hfusion
  by_cases he' : Nat.card H = 3744
  · exact hn (isSolvable_of_order3744 H he')
  have hc : ∀ m ∈ SeedThirteen.socleFactoredDivisors 7488, m ≠ 7488 → m ≠ 3744 →
      SeedThirteen.impossibleProper m := by decide +kernel
  have hm := SeedThirteen.socleFactoredDivisors_eq 7488 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩
  exact SeedThirteen.impossibleProper_sound (hc _ hm he he') (SeedThirteen.sylowNecessary_of_simple H hn)

/-- There are no nonsolvable isomorphism classes of order 7488. -/
theorem gWith_order7488_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 7488 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 7488 ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hn⟩
    exact hn (isSolvable_of_order7488 G hG)
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order7488_nonsolvable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order7488_nonsolvable_eq_zero
