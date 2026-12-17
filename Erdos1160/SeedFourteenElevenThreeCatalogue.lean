module

public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order5616SimpleCount
import Erdos1160.Order3696Count
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SeedThirteenNormalizerIncidenceRows
import Erdos1160.SeedThirteenRepeatedCycleRows
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def thirteenAut (s : ℕ) := if s = 5616 then 1728 ^ 3 else catalogueAut s
private noncomputable def thirteenCap (s : ℕ) := if s = 5616 then 390145172402821632 else catalogueCap s

private theorem proper_socle_cost {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384) (S : Finset ℕ)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n)
    (hs : ∀ s ∈ S, s = 5616 ∨ s ∈ catalogueOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ extraExcluded m ∨ m = 3696)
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
    have hh := (hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩))
    rcases hh with he | hm | hx | h3
    · exact Or.inl he
    · exact Or.inr hm
    · exact (extraExcluded_false H hns hx).elim
    · exact (false_of_proper_normal_size (order3696_has_normal_eleven H h3) (by decide) (by rw [h3]; decide)).elim
  · intro H hi hna h
    let : IsSimpleGroup H := hi
    have hns : ¬ Group.IsSolvable H := fun hn => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hn⟩⟩
    rcases hs _ h with he | hm
    · rw [he]
      exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 432) (r := 3) (M := 144)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel)
        (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
    · have h1 : Nat.card H ≠ 5616 := fun he => (by decide +kernel : 5616 ∉ catalogueOrders) (he ▸ hm)
      simpa only [thirteenAut,ite_eq_right h1] using catalogueAut_le H hi hna hm
  · intro s h
    rcases hs _ h with rfl | hm
    · exact gWith_order5616_nonabelian_simple_le
    · have h1 : s ≠ 5616 := fun he => (by decide +kernel : 5616 ∉ catalogueOrders) (he ▸ hm)
      simpa only [thirteenCap,ite_eq_right h1] using catalogueCap_le hm

theorem gWith_order11088_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11088 = 0 := by
  apply Nat.eq_zero_of_le_zero
  change (classesWith (fun G => IsSimpleGroup G) 11088).ncard ≤ 0
  have he : classesWith (fun G => IsSimpleGroup G) 11088 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
    let : IsSimpleGroup G := hi
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hns : ¬ Group.IsSolvable G := by
      intro hs
      let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
      have hh : (Nat.card G).Prime := IsSimpleGroup.prime_card
      rw [hG] at hh
      exact (by decide : 11088 ≠ 2) (((Nat.dvd_prime hh).mp (by decide : 2 ∣ 11088)).resolve_left (by decide)).symm
    obtain ⟨_,_,hd,ht⟩ := actual_incidence_conditions (a := 1008) 5 (by decide : 2 < 11088)
      hG (by decide) (by decide) hns (default : Sylow 11 G)
    exact (by decide +kernel : ∀ d ∈ socleFactoredDivisors 1008, ¬ primeSylowIncidenceConditions 5 11088 11 d)
      _ (socleFactoredDivisors_eq _ ▸ hd) ht
  rw [he,Set.ncard_empty]

theorem nonsolvable_catalogue_11088 :
    gWith (fun G => ¬ Group.IsSolvable G) 11088 ≤ 6197846977576 := by
  let S : Finset ℕ := {168,336,504,1008}
  have h := proper_socle_cost (fuel := 7) (by decide : 0 < 11088) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [gWith_order11088_simple_eq_zero,zero_add,show singleSocleLiftCharge S 11088 7 thirteenAut thirteenCap = 6197846977576 by decide +kernel] at h

theorem nonsolvable_catalogue_11232 :
    gWith (fun G => ¬ Group.IsSolvable G) 11232 ≤ gWith (fun G => IsSimpleGroup G) 11232 + 358850853253560059612832 := by
  let S : Finset ℕ := {1404,2808,3744,5616}
  have h := proper_socle_cost (fuel := 7) (by decide : 0 < 11232) (by decide) S
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 11232 7 thirteenAut thirteenCap = 358850853253560059612832 by decide +kernel] at h

end Erdos1160.SeedFourteen
