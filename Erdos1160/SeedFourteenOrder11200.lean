module

public import Erdos1160.Order11200Simple
public import Erdos1160.SeedThirteenMarkedSylowRows
import all Erdos1160.SeedFourteenSmallSocleRows
import Erdos1160.SeedFourteenCoprimeSocleRows
import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.Order2800Solvable

public section

open Finset Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem simple_divisor_order11200 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 11200) : Nat.card H = 5600 := by
  let : IsSimpleGroup H := hi
  have ht : ∀ m ∈ socleFactoredDivisors 11200,
      m = 5600 ∨ m = 2800 ∨ m = 11200 ∨ excludedSocleOrder m := by decide +kernel
  rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
  · exact h
  · exact (hns (isSolvable_of_card_dvd_2800 H (h ▸ dvd_rfl))).elim
  · exact (false_of_order11200_simple H h hns).elim
  · exact (excludedSocleOrder_false H hns h).elim

private theorem radical_free_le_11200 :
    gWith (fun G => solvableRadical G = ⊥) 11200 ≤ 795745067024793600 * 5600 ^ 3 := by
  have h := radical_free_le_single_simple_socle_cost (by decide : 1 < 11200) {5600}
    (fun _ => 5600 ^ 4) (fun _ => 795745067024793600)
    (fun H hi hns hd => mem_singleton.mpr (simple_divisor_order11200 H hi hns hd)) (by decide)
    (by
      intro H hi _ hm
      let : IsSimpleGroup H := hi
      have he := mem_singleton.mp hm
      have hr := prime_pow_rank_le_card_of_simple (G := H) (by decide : Nat.Prime 7) (by rw [he]; decide)
      rw [he] at hr
      have h4 : Group.rank H ≤ 4 := by
        by_contra! h
        exact (by decide : ¬ 7 ^ 5 ≤ 5600)
          ((Nat.pow_le_pow_right (by decide : 0 < 7) h).trans hr)
      simpa only [he] using (card_mulAut_le_card_pow_rank H).trans (Nat.pow_le_pow_right Nat.card_pos h4))
    (by
      intro s hs
      obtain rfl := mem_singleton.mp hs
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order5600_simple_le)
  exact h.trans_eq (by decide +kernel)

/-- A nonsolvable group of order 11200 has one nonabelian simple factor, of order 5600. -/
theorem nonsolvable_le_11200 :
    gWith (fun G => ¬ Group.IsSolvable G) 11200 ≤ 139745591765600509126036684800 := by
  let D : Finset ℕ := {5600, 11200}
  let B (d : ℕ) := if d = 5600 then 795745067024793600 else 795745067024793600 * 5600 ^ 3
  have h := nonsolvable_le_sum_of_radical_quotient_cost (fuel := 1) (by decide : 0 < 11200) D B
    (single_socle_terminal_of_aut_divisor (S := {5600})
      (fun H hi hns hd => mem_singleton.mpr (simple_divisor_order11200 H hi hns hd))
      (by
        intro H _ hs d hd hsd _
        rw [mem_singleton.mp hs] at hsd
        exact (by decide +kernel : ∀ d ∈ socleFactoredDivisors 11200, 5600 ∣ d → d ∈ D) _
          (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hsd)
      (by decide))
    (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact radical_free_order5600_le
      · obtain rfl := mem_singleton.mp hd
        exact radical_free_le_11200)
    (by decide)
  exact h.trans_eq (by decide +kernel)

end Erdos1160.SeedFourteen
