module

public import Erdos1160.PrimeSquareSylowLocalIndices
public import Erdos1160.SeedFourteenAdditionalIncidenceRows
public import Erdos1160.SeedFourteenAdditionalSocleRows
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.SeedFourteenAdditionalSocleRows
import Erdos1160.Order2940SimpleDivisors

public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem local_seven_8820 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hs : ¬ Group.IsSolvable G)
    (hg : Nat.card G = 8820) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact false_of_prime_square_local_indices (p := 7) (m := 180) (k := 13) (b := 735)
    hg (by decide) hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem nonsolvable_le_8820 : gWith (fun G => ¬ Group.IsSolvable G) 8820 ≤ 27521280 := by
  apply socle_row_of_extra_exclusions (by decide) {420, 1260, 2940, 8820} {60} (by decide +kernel)
      _ (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  intro G _ hs hg
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with h | h | h | h
  · have := card_eq_sixty_of_simple_dvd_2940 (G := G) hs (by rw [h]; decide)
    omega
  · have := card_eq_sixty_of_simple_dvd_1260 (G := G) hs (h ▸ dvd_rfl)
    omega
  · have := card_eq_sixty_of_simple_dvd_2940 (G := G) hs (h ▸ dvd_rfl)
    omega
  · exact local_seven_8820 G hs h

theorem nonsolvable_zero_9800 : gWith (fun G => ¬ Group.IsSolvable G) 9800 = 0 := by
  apply zero_of_additional_exclusions (by decide) {9800} (by decide +kernel)
  intro G _ hs h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact false_of_prime_square_local_indices (p := 5) (m := 392) (k := 13) (b := 1400)
    (mem_singleton.mp h) (by decide) hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem nonsolvable_zero_13520 : gWith (fun G => ¬ Group.IsSolvable G) 13520 = 0 := by
  apply zero_of_additional_exclusions (by decide) {13520} (by decide +kernel)
  intro G _ hs h
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact false_of_prime_square_local_indices (p := 13) (m := 80) (k := 25) (b := 6760)
    (mem_singleton.mp h) (by decide) hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem nonsolvable_zero_13552 : gWith (fun G => ¬ Group.IsSolvable G) 13552 = 0 := by
  apply zero_of_additional_exclusions (by decide) {13552} (by decide +kernel)
  intro G _ hs h
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact false_of_prime_square_local_indices (p := 11) (m := 112) (k := 21) (b := 6776)
    (mem_singleton.mp h) (by decide) hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen
