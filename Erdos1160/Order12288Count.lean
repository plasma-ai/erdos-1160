module

public import Erdos1160.Order12288MixedSylowCount
public import Erdos1160.Order12288NormalSylowCount

@[expose] public section

open Finset

namespace Erdos1160

/-- The normal and mixed Sylow families bound all classes of order 12288. -/
theorem order12288_count_le : g 12288 ≤ 1981471986697721940277116833451999232 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => HasNormalThree G ∨ HasNormalSylowTwo G,
      fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 12288) (P := fun _ => True) (by
    intro G _ _
    by_cases h3 : HasNormalThree G
    · exact ⟨0, Or.inl h3⟩
    by_cases h2 : HasNormalSylowTwo G
    · exact ⟨0, Or.inr h2⟩
    exact ⟨1, h2, h3⟩)
  have hsum : g 12288 ≤ gWith (F 0) 12288 + gWith (F 1) 12288 := by
    simpa only [Fin.sum_univ_two, g, gWith, and_true] using! hc
  exact hsum.trans ((Nat.add_le_add order12288_normal_sylow_le order12288_mixed_sylow_le).trans_eq
    (by decide))

end Erdos1160

/-- info: 'Erdos1160.order12288_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order12288_count_le
