module

public import Erdos1160.Order7920SimpleCount
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order3168Solvable
import Erdos1160.PrimeOrderGeneratorCensus

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private noncomputable def elevenAut (s : ℕ) : ℕ :=
  if s = 7920 then 1440 ^ 3 else catalogueAut s

private noncomputable def elevenCap (s : ℕ) : ℕ :=
  if s = 7920 then 7817067140941934611391250 else catalogueCap s

theorem nonsolvable_order15840_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 15840 ≤ gWith (fun G => IsSimpleGroup G) 15840 + 2955179696113075719020853036301 := by
  let S : Finset ℕ := {60, 360, 660, 720, 1320, 1980, 3960, 7920}
  have hs : ∀ s ∈ S, s = 7920 ∨ s ∈ catalogueOrders := by decide +kernel
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) 15840 ≤ gWith HasSimpleRadicalSocle 15840 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide) hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact ((by decide : ¬ 10080 ∣ 15840) (hG ▸ mixed_order_dvd h)).elim
    · exact ((by decide : ¬ 3600 ∣ 15840) (h1.trans hd)).elim
  have hcharge : gWith HasSimpleRadicalSocle 15840 ≤ gWith (fun G => IsSimpleGroup G) 15840 +
      singleSocleLiftCharge S 15840 9 elevenAut elevenCap := by
    apply single_radical_socle_lift_bound (by decide) S elevenAut elevenCap _ _ _ (by decide +kernel)
    · intro H hi hns hd
      let : IsSimpleGroup H := hi
      have hc : ∀ m ∈ socleFactoredDivisors 15840, m = 15840 ∨ m ∈ S ∨ m = 3168 ∨ extraExcluded m := by decide +kernel
      rcases hc _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hns (isSolvable_of_order3168 H h)).elim
      · exact (extraExcluded_false H hns h).elim
    · intro H hi hna hm
      let : IsSimpleGroup H := hi
      have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      by_cases he : Nat.card H = 7920
      · rw [elevenAut,ite_eq_left he]
        exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 720) (r := 3) (M := 144)
          (by decide) (by decide) (by decide) (by decide)
          (by rw [← socleFactoredDivisors_eq]; decide +kernel)
          (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
      · rw [elevenAut,ite_eq_right he]
        exact catalogueAut_le H hi hna ((hs _ hm).resolve_left he)
    · intro s hm
      by_cases he : s = 7920
      · subst s
        exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order7920_simple_le
      rw [elevenCap,ite_eq_right he]
      exact catalogueCap_le ((hs _ hm).resolve_left he)
  rw [show singleSocleLiftCharge S 15840 9 elevenAut elevenCap = 2955179696113075719020853036301 by decide +kernel] at hcharge
  exact hSingle.trans hcharge

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order15840_le_simple_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order15840_le_simple_add
