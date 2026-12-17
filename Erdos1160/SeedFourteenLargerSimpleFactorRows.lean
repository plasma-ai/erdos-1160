module

public import Erdos1160.SeedFourteenTwoSocleCatalogue
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order8100MarkedAutomorphisms
import Erdos1160.Order8100SimpleCount
import Erdos1160.Order7560SevenGenerator
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def largerAut (s : ℕ) : ℕ :=
  if s = 7560 then 3240 ^ 4 else if s = 8100 then 100 * 81 ^ 4 * 1944 else markedAut s

private noncomputable def largerCap (s : ℕ) : ℕ :=
  if s = 7560 then 2822326781995470563573760 else
  if s = 8100 then 17815005420160063192200720 else markedCap s

private theorem large_socle_cost {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384) (S : Finset ℕ)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n)
    (hs : ∀ s ∈ S, s = 7560 ∨ s = 8100 ∨ s ∈ catalogueOrders ∪ extraOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ extraExcluded m)
    (hf : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel largerAut largerCap := by
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith HasSimpleRadicalSocle n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG hle hns with h | h | ⟨_,hd,h1,_,_⟩
    · exact h
    · exact (hpair.2 (hG ▸ mixed_order_dvd h)).elim
    · exact (hpair.1 (h1.trans hd)).elim
  apply hSingle.trans
  apply single_radical_socle_lift_bound hn S largerAut largerCap _ _ _ hf
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    exact (hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩)).imp_right
      fun hh => hh.resolve_right (extraExcluded_false H hns)
  · intro H hi hna h
    let : IsSimpleGroup H := hi
    rcases hs _ h with h1 | h2 | hm
    · have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      rw [h1,largerAut,ite_eq_left rfl]
      exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1080) (r := 4) (M := 540)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H h1 hns
    · rw [h2]
      exact card_mulAut_order8100_le h2
    · have h1 : Nat.card H ≠ 7560 := fun he => (by decide +kernel : 7560 ∉ catalogueOrders ∪ extraOrders) (he ▸ hm)
      have h2 : Nat.card H ≠ 8100 := fun he => (by decide +kernel : 8100 ∉ catalogueOrders ∪ extraOrders) (he ▸ hm)
      simpa only [largerAut,ite_eq_right h1,ite_eq_right h2] using markedAut_sound H hi hna hm
  · intro s h
    rcases hs _ h with rfl | rfl | hm
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans Order7560.simple_count_le
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order8100_simple_le
    · have h1 : s ≠ 7560 := fun he => (by decide +kernel : 7560 ∉ catalogueOrders ∪ extraOrders) (he ▸ hm)
      have h2 : s ≠ 8100 := fun he => (by decide +kernel : 8100 ∉ catalogueOrders ∪ extraOrders) (he ▸ hm)
      simpa only [largerCap,ite_eq_right h1,ite_eq_right h2] using markedCap_sound hm

theorem nonsolvable_larger_socle_catalogue_9600 :
    gWith (fun G => ¬ Group.IsSolvable G) 9600 ≤ gWith (fun G => IsSimpleGroup G) 9600 +
      14534231561478086130351635738688 := by
  let S : Finset ℕ := {60,1920,4800}
  have h := large_socle_cost (fuel := 9) (by decide : 0 < 9600) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 9600 9 largerAut largerCap = 14534231561478086130351635738688 by decide +kernel] at h

theorem nonsolvable_larger_socle_catalogue_15120 :
    gWith (fun G => ¬ Group.IsSolvable G) 15120 ≤ gWith (fun G => IsSimpleGroup G) 15120 +
      41465611819702640168056839581539357 := by
  let S : Finset ℕ := {60,168,336,360,504,720,1008,1080,1512,1680,2160,2520,3024,5040,7560}
  have h := large_socle_cost (fuel := 9) (by decide : 0 < 15120) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 15120 9 largerAut largerCap = 41465611819702640168056839581539357 by decide +kernel] at h

theorem nonsolvable_larger_socle_catalogue_16200 :
    gWith (fun G => ¬ Group.IsSolvable G) 16200 ≤ gWith (fun G => IsSimpleGroup G) 16200 +
      64355164729388284241634513181937776 := by
  let S : Finset ℕ := {60,360,1080,1620,3240,5400,8100}
  have h := large_socle_cost (fuel := 9) (by decide : 0 < 16200) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 16200 9 largerAut largerCap = 64355164729388284241634513181937776 by decide +kernel] at h

end Erdos1160.SeedFourteen
