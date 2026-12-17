module

public import Erdos1160.Order3300RadicalQuotients
import Erdos1160.Order660Count
import Erdos1160.FiniteOddNonsolvableCounts
import all Erdos1160.Order2352And3000Count
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

/-!
# Counting nonsolvable groups of order 3300 by their solvable radicals
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_radical_free_660_le : gWith (fun G => solvableRadical G = ⊥) 660 ≤ 80 := by
  have hcover : classesWith (fun G => solvableRadical G = ⊥) 660 ⊆
      classesWith (fun G => ¬ HasNormalPrime 11 G) 660 := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    refine ⟨G, ⟨hG, ?_⟩, rfl⟩
    rintro ⟨K, hn, hc⟩
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    let : IsCyclic K := isCyclic_of_prime_card hc
    have hs : Group.IsSolvable K := inferInstance
    have hb : K = ⊥ := le_bot_iff.mp (hR ▸ @le_solvableRadical G _ _ K hn hs)
    rw [hb, Subgroup.card_bot] at hc
    contradiction
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans nonnormal_eleven_order660_classes_le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lift_values : refinedRadicalChiefLiftMultiplier 60 6 3300 = 288000 ∧
    refinedRadicalChiefLiftMultiplier 660 3 3300 = 3300 := by
  decide +kernel

/-- At most 552,000 nonsolvable isomorphism classes have order 3300. -/
theorem gWith_order3300_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 3300 ≤ 552000 := by
  have aux {d f B M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ B)
      (hdf : 3300 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 3300 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 3300 ≤ B * M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 3300 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 3300 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans (Nat.mul_le_mul_right _ hB)
  exact (nonsolvable_count_le_two_terminals order3300_radical_quotient_cover).trans
    (Nat.add_le_add (aux gWith_order_sixty_radical_free_le_one (by decide) lift_values.1)
      (aux gWith_radical_free_660_le (by decide) lift_values.2))

end Erdos1160
