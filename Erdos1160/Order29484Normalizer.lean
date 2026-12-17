module

public import Erdos1160.KleinSearch
public import Erdos1160.MultipleMoments
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SimpleCharacterTest

/-! # The normalizer and the two possible centralizers at order 29484 -/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.CharacterRows

local instance order29484NormalizerPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem thirteen_29484 (hG : Nat.card G = 29484) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 13 G) : Nat.card P = 13 ∧ Nat.card (normalizer (P : Set G)) = 78 ∧
      (Nat.card (centralizer (P : Set G)) = 13 ∨ Nat.card (centralizer (P : Set G)) = 39) := by
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions (a := 2268) 3
    (by decide) hG rfl (by decide) hns P
  have hc : ∀ r ∈ socleFactoredDivisors 2268, primeSylowIncidenceConditions 3 29484 13 r →
      r = 378 := by decide +kernel
  rw [← socleFactoredDivisors_eq] at hr
  refine ⟨hP, by rw [hN, hc _ hr hcond], ?_⟩
  obtain ⟨_, r, hr, hcond, b, hb, h, hC⟩ := actual_choice (a := 2268)
    (by decide) (by decide) rfl (by decide) hG hns P (few_one G)
  have h' := realized_choice h
  rw [hc _ hr hcond] at hC h'
  have ht : ∀ t ∈ socleFactoredDivisors 12, characterChoice 29484 13 378 t 1 0 →
      t = 2 ∨ t = 6 := by decide +kernel
  rcases ht b hb h' with rfl | rfl <;> rw [hC] <;> decide

theorem moments_29484 :
    multipleMoments 29484 13 6 2 (fun u => decide (u ≠ 273)) = false := by decide +kernel

theorem section_29484_class :
    Klein.sectionTest 7371 (fun k _ => decide (k = 27)) = false := by decide +kernel

theorem section_29484_degree :
    Klein.sectionTest 7371 (fun _ d => decide (d ≠ 7 ∧ d ≠ 13)) = false := by decide +kernel

end Erdos1160.CharacterRows
