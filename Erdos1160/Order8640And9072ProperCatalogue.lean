module

public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order4320SimpleCount
import Erdos1160.Order4536Simple
import Erdos1160.PrimeOrderGeneratorCensus

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def factorAut (s : ℕ) := if s = 4536 then 972 ^ 4 else catalogueAut s
private noncomputable def factorCap (s : ℕ) := if s = 4536 then 7160910155660613253120 else catalogueCap s

private theorem properCatalogue {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384) (S : Finset ℕ)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n)
    (hs : ∀ s ∈ S, s = 4536 ∨ s ∈ catalogueOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ m = 4320 ∨ extraExcluded m)
    (hf : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel factorAut factorCap := by
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith HasSimpleRadicalSocle n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG hle hns with h | h | ⟨_,hd,h1,_,_⟩
    · exact h
    · exact (hpair.2 (hG ▸ mixed_order_dvd h)).elim
    · exact (hpair.1 (h1.trans hd)).elim
  apply hSingle.trans
  apply single_radical_socle_lift_bound hn S factorAut factorCap _ _ _ hf
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    rcases hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (false_of_simple_order4320 h).elim
    · exact (extraExcluded_false H hns h).elim
  · intro H hi hna h
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 4536
    · have hn : ¬ Group.IsSolvable H := fun z => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr z⟩⟩
      rw [he, factorAut, ite_eq_left rfl]
      exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 648) (r := 4) (M := 162)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hn
    · rw [factorAut, ite_eq_right he]
      exact catalogueAut_le H hi hna ((hs _ h).resolve_left he)
  · intro s h
    by_cases he : s = 4536
    · subst s
      exact gWith_order4536_nonabelian_simple_le
    · rw [factorCap, ite_eq_right he]
      exact catalogueCap_le ((hs _ h).resolve_left he)

theorem nonsolvable_le_simple_add_8640 :
    gWith (fun G => ¬ Group.IsSolvable G) 8640 ≤ gWith (fun G => IsSimpleGroup G) 8640 +
      16494786038868767683309709691 := by
  let S : Finset ℕ := {60, 360, 720, 1080, 2160}
  have h := properCatalogue (fuel := 8) (by decide : 0 < 8640) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 8640 8 factorAut factorCap = 16494786038868767683309709691 by decide +kernel] at h

theorem nonsolvable_le_simple_add_9072 :
    gWith (fun G => ¬ Group.IsSolvable G) 9072 ≤ gWith (fun G => IsSimpleGroup G) 9072 +
      3450868958153603172351682090560 := by
  let S : Finset ℕ := {168, 336, 504, 1008, 1512, 2268, 3024, 4536}
  have h := properCatalogue (fuel := 6) (by decide : 0 < 9072) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 9072 6 factorAut factorCap = 3450868958153603172351682090560 by decide +kernel] at h

end Erdos1160.SeedFourteen

#print axioms Erdos1160.SeedFourteen.nonsolvable_le_simple_add_8640
#print axioms Erdos1160.SeedFourteen.nonsolvable_le_simple_add_9072
