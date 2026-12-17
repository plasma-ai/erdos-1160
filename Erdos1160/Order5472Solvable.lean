module

public import Erdos1160.Order5472CharacterColumns
public import Erdos1160.Order5472TripleFusion
public import Erdos1160.SeedThirteenFullSimpleRows
import all Erdos1160.SeedThirteenInverseFusionRows

/-!
# Solvability at order 5472
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every group of order 5472 is solvable. -/
theorem isSolvable_of_order5472 (G : FiniteGrp.{0}) (hG : Nat.card G = 5472) : Group.IsSolvable G := by
  by_contra hn
  have hc : ∀ m ∈ SeedThirteen.socleFactoredDivisors 5472, m ≠ 5472 →
      SeedThirteen.impossibleProper m := by decide +kernel
  let : IsSimpleGroup G := SeedThirteen.isSimpleGroup_of_excluded_proper_simple_divisors
    (by decide : 1 < 5472) (fun m hm he => SeedThirteen.impossibleProper_sound (hc m hm he)) G hG hn
  obtain ⟨x, hx, hcent, hfusion⟩ := exists_order5472_triple_fusion G hG hn
  let : Fintype G := Fintype.ofFinite G
  exact false_of_order5472_triple_fusion hG x hx hcent hfusion

/-- There are no nonsolvable isomorphism classes of order 5472. -/
theorem gWith_order5472_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 5472 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 5472 ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hn⟩
    exact hn (isSolvable_of_order5472 G hG)
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order5472_nonsolvable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order5472_nonsolvable_eq_zero
