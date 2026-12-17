module

public import Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenNormalizerIncidenceRows
import Erdos1160.Order1716Count

public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem socle_row_of_extra_exclusions {n B : ℕ} (hn : 0 < n) (E D : Finset ℕ)
    (hdiv : ∀ m ∈ socleFactoredDivisors n, m ∈ simpleSocleOrders ∨ m ∈ E ∨ excludedSocleOrder m)
    (he : ∀ (H : FiniteGrp.{0}) [IsSimpleGroup H], ¬ Group.IsSolvable H → Nat.card H ∈ E → False)
    (hterm : primeSocleTerminalCertificate n D) (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d)
    (hc : ∑ d ∈ D, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d fuel n = B) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ B := by
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ simpleSocleOrders := by
    let : IsSimpleGroup H := hi
    exact (hdiv _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_right
      (fun h => h.elim (he H hs) (excludedSocleOrder_false H hs))
  refine (nonsolvable_le_sum_of_radical_quotient_cost hn D primeSocleTerminalCap ?_
    (fun d hd => terminal_le (hterm.2.2 hd)) hu).trans_eq hc
  intro G hG hns
  obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds
    hclass (fun H hi => @simpleAutMultiple_dvd_bound H hi) hterm.1 G hG hns
  have hq : Nat.card (G ⧸ solvableRadical G) ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  exact hterm.2.1 s hs (hd.trans hq) _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨Nat.dvd_gcd hq ha, (Nat.gcd_pos_of_pos_left _ hn).ne'⟩) hd

theorem nonsolvable_le_12012 : gWith (fun G => ¬ Group.IsSolvable G) 12012 ≤ 406224 := by
  apply socle_row_of_extra_exclusions (by decide) {1716, 12012} {1092} (by decide +kernel)
      _ (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  intro G _ hs hg
  rcases mem_insert.mp hg with h | h
  · exact false_of_proper_normal_size (order1716_normal_thirteen G h) (by decide) (by rw [h]; decide)
  · exact repeated_not_simple (p := 13) (q := 924) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) G (mem_singleton.mp h) hs

theorem nonsolvable_le_14160 : gWith (fun G => ¬ Group.IsSolvable G) 14160 ≤ 14753280 := by
  apply socle_row_of_extra_exclusions (by decide) {7080} {60, 120} (by decide +kernel)
      _ (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  intro G _ hs hg
  apply false_of_prime_sylow_incidence_test 5 (by decide : 2 < 7080) (by decide : Nat.Prime 3)
    (by decide : Nat.Prime 5) (a := 2360) (b := 1416) (by decide) (by decide) (by decide) (by decide)
    (by decide) _ G (mem_singleton.mp hg) hs
  simpa only [incidenceCertificate, socleFactoredDivisors_eq] using
    (by decide +kernel : incidenceCertificate 7080 3 5 2360 1416)

end Erdos1160.SeedFourteen
