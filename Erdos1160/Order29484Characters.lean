module

public import Erdos1160.KleinThirteen
public import Erdos1160.SmallDegreeExclusions

/-!
# Exclusion of the simple order 29484

The involution section excludes class size 273. The character rows
for a self-centralizing Sylow subgroup of order thirteen force that size.
-/

@[expose] public section

open Erdos1160.CharacterRows Erdos1160.Klein

namespace Erdos1160.SeedFifteen

local instance order29484CharactersPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem simple_29484_eq_zero : gWith (fun G => IsSimpleGroup G) 29484 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  have hkeep (y : G) (hy : orderOf y = 2) : Nat.card (ConjClasses.mk y).carrier ≠ 273 := by
    intro hu
    have hC := ConjClasses.nat_card_carrier_mul_card_centralizer y
    rw [hu, hG] at hC
    have h := possible_of_simple (m := 7371) (by decide) (by decide) hG hns
      (fun k _ => decide (k = 27)) (by
        intro P t K h S _ _ _
        have he := Subgroup.card_centralizer_eq_of_isConj (S.fusion t y S.order hy)
        rw [S.centralizer_card] at he
        exact decide_eq_true (by omega))
    exact Bool.false_ne_true (section_29484_class.symm.trans h.test)
  have rows := moment_rows_of_normalizer (p := 13) (t := 6) hG hns (by decide) (by decide)
    (self_centralizing_29484 hG hns) (fun u => decide (u ≠ 273))
    (fun y hy => decide_eq_true (hkeep y hy))
  have h := rows.multiple (k := 2) (by decide) rfl (by decide) (degree_sum hG)
    degree_one (degree_mem hG (by decide) hns)
  exact Bool.false_ne_true (moments_29484.symm.trans h)

end Erdos1160.SeedFifteen
