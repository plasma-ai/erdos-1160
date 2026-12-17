module

public import Erdos1160.Order4032ProperRadical
public import Erdos1160.Order4032NonsimpleSocle
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Reducing the order-4032 count to nonabelian simple groups
-/

@[expose] public section

namespace Erdos1160

/-- The two nonsimple families contribute at most 1,306,800,403,330,265,344 classes. -/
theorem gWith_order4032_nonsolvable_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 4032 ≤
      gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 4032 + 1306800403330265344 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G,
      fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥,
      fun G => solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 4032) (P := fun G => ¬ Group.IsSolvable G) (by
    intro G _ hn
    by_cases hs : IsSimpleGroup G
    · exact ⟨0, hn, hs⟩
    by_cases hr : solvableRadical G = ⊥
    · exact ⟨2, hr, hs⟩
    · exact ⟨1, hn, hr⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change _ ≤ gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 4032 +
    (gWith (fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥) 4032 +
      gWith (fun G => solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) 4032) at h
  exact h.trans (Nat.add_le_add_left (Nat.add_le_add gWith_order4032_nontrivial_radical_nonsolvable_le
    gWith_order4032_radical_free_nonsimple_le) _)

/-- A bound from a marked action of the simple groups completes the order-specific estimate. -/
theorem gWith_order4032_nonsolvable_le_of_simple_cap {B : ℕ}
    (h : gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 4032 ≤ B) :
    gWith (fun G => ¬ Group.IsSolvable G) 4032 ≤ B + 1306800403330265344 :=
  gWith_order4032_nonsolvable_le_simple_add.trans (Nat.add_le_add_right h _)

end Erdos1160
