module

public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order3120NonsolvableCount
import Erdos1160.Order3120SimpleDivisors
import Erdos1160.Order7800ThirteenPair
import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.DihedralBinaryKernelCount

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

theorem proper_pair_le_15600 : gWith (fun G => ¬ Group.IsSolvable G) 15600 ≤
    gWith (fun G => IsSimpleGroup G) 15600 + 10 ^ 25 := by
  let S : Finset ℕ := {60, 7800}
  let A (k : ℕ) := if k = 7800 then 7800 ^ 3 else catalogueAut k
  let C (k : ℕ) := if k = 7800 then 90074500185897175 else catalogueCap k
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) 15600 ≤ gWith HasSimpleRadicalSocle 15600 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide : 15600 ≤ 16384) hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact (by decide : ¬ 10080 ∣ 15600) (hG ▸ mixed_order_dvd h) |>.elim
    · exact (by decide : ¬ 3600 ∣ 15600) (h1.trans hd) |>.elim
  apply hSingle.trans
  apply (single_radical_socle_lift_bound (n := 15600) (fuel := 9) (by decide) S A C ?_ ?_ ?_ (by decide +kernel)).trans
  · exact Nat.add_le_add_left (by decide +kernel : singleSocleLiftCharge S 15600 9 A C ≤ 10 ^ 25) _
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 15600, m = 15600 ∨ m ∈ S ∨ (m ∣ 3120 ∧ m ≠ 3120) ∨
        m = 3120 ∨ m = 5200 ∨ extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr ((card_sixty_of_simple_proper_dvd_3120 H hns h.1 h.2) ▸ (by decide : 60 ∈ S))
    · let : Fintype H := Fintype.ofFinite _
      obtain ⟨x, hx, hc, hf⟩ := Order3120.exists_generator_with_sixfold_fusion H h hns
      exact (Order3120.false_of_sixfold_fusion h x hx hc hf).elim
    · exact (repeated_not_simple (p := 13) (q := 400) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) H h hns).elim
    · exact (extraExcluded_false H hns h).elim
  · intro H hi hna hm
    let : IsSimpleGroup H := hi
    by_cases h : Nat.card H = 7800
    · have hr := prime_pow_rank_le_card_of_simple (by decide : Nat.Prime 13) (h ▸ (by decide : 13 ∣ 7800))
      have hk : Group.rank H ≤ 3 := by
        by_contra! hgt
        have h4 := (Nat.pow_le_pow_right (by decide : 0 < 13) (show 4 ≤ Group.rank H by omega)).trans hr
        rw [h] at h4
        exact (by decide : ¬ 13 ^ 4 ≤ 7800) h4
      simpa [A, h] using (card_mulAut_le_card_pow_rank H).trans (Nat.pow_le_pow_right (Nat.card_pos (α := H)) hk)
    · have h60 : Nat.card H = 60 := by simpa [S, h] using hm
      simpa [A, h] using catalogueAut_le H hi hna (h60 ▸ (by decide +kernel : 60 ∈ catalogueOrders))
  · intro k hk
    by_cases h : k = 7800
    · subst k
      exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans simple_pair_le_7800
    · have h60 : k = 60 := by simpa [S, h] using hk
      simpa [C, h] using catalogueCap_le (h60 ▸ (by decide +kernel : 60 ∈ catalogueOrders))

end Erdos1160.SeedFourteen
