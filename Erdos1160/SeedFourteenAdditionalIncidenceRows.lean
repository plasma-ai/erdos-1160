module

public import Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedThirteenNormalizerIncidenceRows
import Erdos1160.Order4928Simple

public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem zero_of_additional_exclusions {n : ℕ} (hn : 0 < n) (E : Finset ℕ)
    (hdiv : ∀ m ∈ socleFactoredDivisors n, m ∈ E ∨ excludedSocleOrder m)
    (he : ∀ (G : FiniteGrp.{0}) [IsSimpleGroup G], ¬ Group.IsSolvable G → Nat.card G ∈ E → False) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hsolv (G : FiniteGrp.{0}) (hg : Nat.card G = n) : Group.IsSolvable G := by
    refine isSolvable_of_simple_divisor_orders (n := n) ?_ G hg
    intro H hd hs
    let : IsSimpleGroup H := hs
    by_contra hns
    apply he H hns
    exact (hdiv _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_right
      (excludedSocleOrder_false H hns)
  have hz : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun G ⟨hg, hns⟩ => hns (hsolv G hg)
  simp [gWith, hz]

theorem nonsolvable_zero_8960 : gWith (fun G => ¬ Group.IsSolvable G) 8960 = 0 := by
  apply zero_of_additional_exclusions (by decide) {4480, 8960} (by decide +kernel)
  intro G _ hns hg
  rcases mem_insert.mp hg with h | h
  · exact false_of_no_nonsolvable incidence_nonsolvable_4480 G h hns
  · have he := mem_singleton.mp h
    apply false_of_prime_sylow_incidence_test 5 (by decide : 2 < 8960) (by decide : Nat.Prime 5)
      (by decide : Nat.Prime 7) (a := 1792) (b := 1280) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ G he hns
    simpa only [incidenceCertificate, socleFactoredDivisors_eq] using
      (by decide +kernel : incidenceCertificate 8960 5 7 1792 1280)

theorem nonsolvable_zero_9856 : gWith (fun G => ¬ Group.IsSolvable G) 9856 = 0 := by
  apply zero_of_additional_exclusions (by decide) {2464, 4928, 9856} (by decide +kernel)
  intro G _ hns hg
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with h | h | h
  · exact hns (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder (n := 2464) (by decide) G (h ▸ dvd_rfl))
  · exact Order4928.false_of_order4928_simple h hns
  · exact repeated_not_simple (p := 11) (q := 896) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) G h hns

theorem nonsolvable_le_9660 : gWith (fun G => ¬ Group.IsSolvable G) 9660 ≤ 108000 :=
  incidence_row (p := 5) (q := 7) (a := 1932) (b := 1380) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) {60} (by decide +kernel) 8 (by decide +kernel)
    (by decide +kernel)

end Erdos1160.SeedFourteen
