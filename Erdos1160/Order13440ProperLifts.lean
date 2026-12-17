module

public import Erdos1160.Order6720SimpleCount
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def sevenAut (s : ℕ) : ℕ :=
  if s = 6720 then 720 ^ 4 else catalogueAut s

private noncomputable def sevenCap (s : ℕ) : ℕ :=
  if s = 6720 then 46009701534740225458176000 else catalogueCap s

theorem nonsolvable_order13440_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 13440 ≤ gWith (fun G => IsSimpleGroup G) 13440 + 1936502742441315362750613906791311 := by
  let S : Finset ℕ := {60, 168, 336, 1344, 1680, 1920, 2688, 3360, 6720}
  have hs : ∀ s ∈ S, s = 6720 ∨ s ∈ catalogueOrders := by decide +kernel
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) 13440 ≤ gWith HasSimpleRadicalSocle 13440 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact ((by decide : ¬ 10080 ∣ 13440) (hG ▸ mixed_order_dvd h)).elim
    · exact ((by decide : ¬ 3600 ∣ 13440) (h1.trans hd)).elim
  have hcharge : gWith HasSimpleRadicalSocle 13440 ≤ gWith (fun G => IsSimpleGroup G) 13440 +
      singleSocleLiftCharge S 13440 9 sevenAut sevenCap := by
    apply single_radical_socle_lift_bound (by decide) S sevenAut sevenCap _ _ _ (by decide +kernel)
    · intro H hi hns hd
      let : IsSimpleGroup H := hi
      have hc : ∀ m ∈ socleFactoredDivisors 13440, m = 13440 ∨ m ∈ S ∨ extraExcluded m := by decide +kernel
      rcases hc _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (extraExcluded_false H hns h).elim
    · intro H hi hna hm
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      by_cases he : Nat.card H = 6720
      · rw [sevenAut,ite_eq_left he]
        exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 960) (r := 4) (M := 120)
          (by decide) (by decide) (by decide) (by decide)
          (by rw [← socleFactoredDivisors_eq]; decide +kernel)
          (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
      · rw [sevenAut,ite_eq_right he]
        exact catalogueAut_le H hi hna ((hs _ hm).resolve_left he)
    · intro s hm
      by_cases he : s = 6720
      · subst s
        exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order6720_simple_le
      rw [sevenCap,ite_eq_right he]
      exact catalogueCap_le ((hs _ hm).resolve_left he)
  rw [show singleSocleLiftCharge S 13440 9 sevenAut sevenCap = 1936502742441315362750613906791311 by decide +kernel] at hcharge
  exact hSingle.trans hcharge

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order13440_le_simple_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order13440_le_simple_add
