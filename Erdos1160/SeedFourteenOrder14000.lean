module

public import Erdos1160.SharedSylowPermutationDegree
import Erdos1160.SharedSylowPrimeIndexRows
import Erdos1160.Order2800Solvable
import all Erdos1160.SeedFourteenAdditionalIncidenceRows

public section

open Equiv Finset Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem false_of_order14000_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 14000) : False := by
  obtain ⟨f, hf⟩ := exists_faithful_action_of_shared_sylow_index
    (p := 5) (a := 3) (m := 112) (u := 125) (v := 25) (d := 1)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h := card_dvd_of_injective f hf
  rw [hG, Nat.card_perm, Nat.card_fin] at h
  exact (by decide : ¬ 14000 ∣ Nat.factorial 1) h

/-- Every group of order 14000 is solvable. -/
theorem nonsolvable_zero_14000 : gWith (fun G => ¬ Group.IsSolvable G) 14000 = 0 := by
  apply zero_of_additional_exclusions (by decide) {2800, 7000, 14000} (by decide +kernel)
  intro G _ hns hg
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with h | h | h
  · exact hns (isSolvable_of_card_dvd_2800 G (h ▸ dvd_rfl))
  · exact false_of_simple_order7000 G h
  · exact false_of_order14000_simple G h

end Erdos1160.SeedFourteen
