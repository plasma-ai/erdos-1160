module

public import Erdos1160.OrderElevenThreeNormalizer
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import Erdos1160.Order4620ReciprocalNormalizer
import Erdos1160.Order3960NonsolvableCount
import Erdos1160.Order1980Simple

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private theorem eleven_three_socle_lifts {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n) (S : Finset ℕ) (hs : S ⊆ catalogueOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ m = 1980 ∨ m = 3960 ∨ m = 4620 ∨ m = 5940 ∨ extraExcluded m)
    (hf : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel catalogueAut catalogueCap := by
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith HasSimpleRadicalSocle n := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG hle hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact (hpair.2 (hG ▸ mixed_order_dvd h)).elim
    · exact (hpair.1 (h1.trans hd)).elim
  apply hSingle.trans
  apply single_radical_socle_lift_bound hn S catalogueAut catalogueCap _
    (fun H hi hna hm => catalogueAut_le H hi hna (hs hm)) (fun _ hm => catalogueCap_le (hs hm)) hf
  intro H hi hns hd
  let : IsSimpleGroup H := hi
  rcases hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (order1980_not_simple h hi).elim
  · exact (order3960_not_simple_of_nonsolvable H h hns hi).elim
  · exact (false_of_simple_order4620 H h hns).elim
  · exact (false_of_simple_order_5940 H h hns).elim
  · exact (extraExcluded_false H hns h).elim

theorem nonsolvable_order11880_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 11880 ≤ gWith (fun G => IsSimpleGroup G) 11880 + 19377031101386768 := by
  let S : Finset ℕ := {60, 360, 660, 1080, 1320}
  have h := eleven_three_socle_lifts (fuel := 8) (by decide : 0 < 11880) (by decide) (by decide)
    S (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 11880 8 catalogueAut catalogueCap = 19377031101386768 by decide +kernel] at h

theorem nonsolvable_order13860_le :
    gWith (fun G => ¬ Group.IsSolvable G) 13860 ≤ 34932776 := by
  let S : Finset ℕ := {60, 660}
  have h := eleven_three_socle_lifts (fuel := 8) (by decide : 0 < 13860) (by decide) (by decide)
    S (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he : {G : FiniteGrp.{0} | Nat.card G = 13860 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_simple_order_13860 G hG
      (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide)))
  have hz : gWith (fun G => IsSimpleGroup G) 13860 = 0 := by simp [gWith, he]
  rwa [hz, zero_add, show singleSocleLiftCharge S 13860 8 catalogueAut catalogueCap = 34932776 by decide +kernel] at h

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order11880_le_simple_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order11880_le_simple_add

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order13860_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order13860_le
