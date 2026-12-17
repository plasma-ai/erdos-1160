module

public import Erdos1160.Order3744SylowFusion
public import Erdos1160.Order3744FusionObstruction
import Erdos1160.FiniteOddNonsolvableCounts

/-!
# Solvability at order 3744
-/

@[expose] public section

namespace Erdos1160

/-- A group of order 3744 is solvable. -/
theorem isSolvable_of_order3744 (G : FiniteGrp.{0}) (hG : Nat.card G = 3744) : Group.IsSolvable G := by
  classical
  by_contra hn
  let : Fintype G := Fintype.ofFinite _
  let : IsSimpleGroup G := isSimpleGroup_of_order3744_nonsolvable G hG hn
  obtain ⟨x, hx, hc, hf⟩ := Order3744.exists_generator_with_fusion G hG hn
  exact Order3744.false_of_order3744_power_fusion hG x hx hc hf

/-- Order 3744 contributes zero to the nonsolvable subtotal. -/
theorem gWith_order3744_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 3744 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 3744 ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_order3744 G hG)
  simp [gWith, he]

end Erdos1160
