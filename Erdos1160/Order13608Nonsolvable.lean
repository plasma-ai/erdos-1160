module

public import Erdos1160.Order13608SimpleCount
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order4536Simple
import Erdos1160.Order6804SimpleCount
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def ternarySevenAut (s : ℕ) : ℕ :=
  if s = 4536 ∨ s = 6804 then 972 ^ 4 else catalogueAut s

private noncomputable def ternarySevenCap (s : ℕ) : ℕ :=
  if s = 4536 then 7160910155660613253120 else if s = 6804 then 213458046676875 else catalogueCap s

theorem nonsolvable_order13608_le :
    gWith (fun G => ¬ Group.IsSolvable G) 13608 ≤ 5835656465037157314202652761026 := by
  let S : Finset ℕ := {168, 504, 1512, 2268, 4536, 6804}
  have hs : ∀ s ∈ S, s = 4536 ∨ s = 6804 ∨ s ∈ catalogueOrders := by decide +kernel
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) 13608 ≤ gWith HasSimpleRadicalSocle 13608 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact ((by decide : ¬ 10080 ∣ 13608) (hG ▸ mixed_order_dvd h)).elim
    · exact ((by decide : ¬ 3600 ∣ 13608) (h1.trans hd)).elim
  have hcharge : gWith HasSimpleRadicalSocle 13608 ≤ gWith (fun G => IsSimpleGroup G) 13608 +
      singleSocleLiftCharge S 13608 8 ternarySevenAut ternarySevenCap := by
    apply single_radical_socle_lift_bound (by decide) S ternarySevenAut ternarySevenCap _ _ _ (by decide +kernel)
    · intro H hi hns hd
      let : IsSimpleGroup H := hi
      have hc : ∀ m ∈ socleFactoredDivisors 13608, m = 13608 ∨ m ∈ S ∨ extraExcluded m := by decide +kernel
      exact (hc _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩)).imp_right
        fun hh => hh.resolve_right (extraExcluded_false H hns)
    · intro H hi hna hm
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      by_cases he : Nat.card H = 4536 ∨ Nat.card H = 6804
      · rw [ternarySevenAut,ite_eq_left he]
        rcases he with he | he
        · exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 648) (r := 4) (M := 162)
            (by decide) (by decide) (by decide) (by decide)
            (by rw [← socleFactoredDivisors_eq]; decide +kernel)
            (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
        · exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 972) (r := 4) (M := 162)
            (by decide) (by decide) (by decide) (by decide)
            (by rw [← socleFactoredDivisors_eq]; decide +kernel)
            (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
      · rw [ternarySevenAut,ite_eq_right he]
        exact catalogueAut_le H hi hna ((or_assoc.mpr (hs _ hm)).resolve_left he)
    · intro s hm
      by_cases h1 : s = 4536
      · subst s
        exact gWith_order4536_nonabelian_simple_le
      by_cases h2 : s = 6804
      · subst s
        exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order6804_simple_le
      rw [ternarySevenCap,ite_eq_right h1,ite_eq_right h2]
      exact catalogueCap_le (((hs _ hm).resolve_left h1).resolve_left h2)
  rw [show singleSocleLiftCharge S 13608 8 ternarySevenAut ternarySevenCap = 5835654923956918693717568248770 by decide +kernel] at hcharge
  exact (hSingle.trans hcharge).trans (Nat.add_le_add_right gWith_order13608_simple_le _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order13608_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order13608_le
