module

public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order4680And6240SimpleCount
import Erdos1160.SeedThirteenRepeatedCycleRows
import Erdos1160.CentralizingSylowFixedCountScreen
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def thirteenAut (s : ℕ) : ℕ :=
  if s = 4680 ∨ s = 6240 then 480 ^ 3 else if s = 7020 then 324 ^ 3 else catalogueAut s

private noncomputable def thirteenCap (s : ℕ) : ℕ :=
  if s = 4680 then 319830986772877770815625 else if s = 6240 then 20575793482388469922471875 else
  if s = 7020 then 1723680 else catalogueCap s

private theorem thirteen_socle_cost {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384) (S : Finset ℕ)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n)
    (hs : ∀ s ∈ S, s = 4680 ∨ s = 6240 ∨ s = 7020 ∨ s ∈ catalogueOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ extraExcluded m)
    (hf : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel thirteenAut thirteenCap := by
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith HasSimpleRadicalSocle n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG hle hns with h | h | ⟨_,hd,h1,_,_⟩
    · exact h
    · exact (hpair.2 (hG ▸ mixed_order_dvd h)).elim
    · exact (hpair.1 (h1.trans hd)).elim
  apply hSingle.trans
  apply single_radical_socle_lift_bound hn S thirteenAut thirteenCap _ _ _ hf
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    exact (hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩)).imp_right
      fun hh => hh.resolve_right (extraExcluded_false H hns)
  · intro H hi hna h
    let : IsSimpleGroup H := hi
    have hns : ¬ Group.IsSolvable H := fun hn => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hn⟩⟩
    rcases hs _ h with he | he | he | hm
    · rw [he]
      exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 360) (r := 3) (M := 40)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
    · rw [he]
      exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 480) (r := 3) (M := 40)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
    · rw [he]
      exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 540) (r := 3) (M := 27)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
    · have h1 : ¬ (Nat.card H = 4680 ∨ Nat.card H = 6240) := by
        rintro (he | he) <;> rw [he] at hm <;> exact (by decide +kernel : _ ∉ catalogueOrders) hm
      have h2 : Nat.card H ≠ 7020 := fun he => (by decide +kernel : 7020 ∉ catalogueOrders) (he ▸ hm)
      simpa only [thirteenAut,ite_eq_right h1,ite_eq_right h2] using catalogueAut_le H hi hna hm
  · intro s h
    rcases hs _ h with rfl | rfl | rfl | hm
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order4680_simple_le
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order6240_simple_le
    · apply (Higman.gWith_le_of_order_cover (Q := fun G => ¬ Group.IsSolvable G) _).trans repeatedCycle_nonsolvable_7020
      rintro G _ ⟨hi,hna⟩ hn
      let : IsSimpleGroup G := hi
      exact hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hn⟩⟩
    · have h1 : s ≠ 4680 := fun he => (by decide +kernel : 4680 ∉ catalogueOrders) (he ▸ hm)
      have h2 : s ≠ 6240 := fun he => (by decide +kernel : 6240 ∉ catalogueOrders) (he ▸ hm)
      have h3 : s ≠ 7020 := fun he => (by decide +kernel : 7020 ∉ catalogueOrders) (he ▸ hm)
      simpa only [thirteenCap,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3] using catalogueCap_le hm

theorem nonsolvable_thirteen_catalogue_12480 :
    gWith (fun G => ¬ Group.IsSolvable G) 12480 ≤ 1038892388719321279711384472721 := by
  let S : Finset ℕ := {60,1560,3120,6240}
  have h := thirteen_socle_cost (fuel := 8) (by decide : 0 < 12480) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hz : gWith (fun G => IsSimpleGroup G) 12480 = 0 :=
    simple_zero_of_centralizing_fixed_count (p := 13) (a := 960)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rwa [hz,zero_add,show singleSocleLiftCharge S 12480 8 thirteenAut thirteenCap = 1038892388719321279711384472721 by decide +kernel] at h

theorem nonsolvable_thirteen_catalogue_14040 :
    gWith (fun G => ¬ Group.IsSolvable G) 14040 ≤ 7626689710605412617296003894 := by
  let S : Finset ℕ := {60,360,1080,1404,1560,2808,4680,7020}
  have h := thirteen_socle_cost (fuel := 8) (by decide : 0 < 14040) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hz : gWith (fun G => IsSimpleGroup G) 14040 = 0 :=
    simple_zero_of_centralizing_fixed_count (p := 13) (a := 1080)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  rwa [hz,zero_add,show singleSocleLiftCharge S 14040 8 thirteenAut thirteenCap = 7626689710605412617296003894 by decide +kernel] at h

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_thirteen_catalogue_14040' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_thirteen_catalogue_14040
