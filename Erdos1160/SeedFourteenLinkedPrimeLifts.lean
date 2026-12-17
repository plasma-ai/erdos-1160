module

public import Erdos1160.Order9240Simple
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import Erdos1160.Order4620ReciprocalNormalizer
import Erdos1160.Order5460Simple

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private theorem linked_prime_socle_lifts {n fuel : ℕ} (hn : 0 < n) (hle : n ≤ 16384)
    (hpair : ¬ 3600 ∣ n ∧ ¬ 10080 ∣ n) (S : Finset ℕ) (hs : S ⊆ catalogueOrders)
    (hc : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ m = 4620 ∨ m = 5460 ∨ extraExcluded m)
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
  rcases hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (false_of_simple_order4620 H h hns).elim
  · exact (false_of_order5460_simple h hns).elim
  · exact (extraExcluded_false H hns h).elim

theorem nonsolvable_order9240_le :
    gWith (fun G => ¬ Group.IsSolvable G) 9240 ≤ 690655175256 := by
  let S : Finset ℕ := {60, 168, 660, 1320}
  have h := linked_prime_socle_lifts (fuel := 8) (by decide : 0 < 9240) (by decide) (by decide)
    S (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he : {G : FiniteGrp.{0} | Nat.card G = 9240 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_order9240_simple G hG (nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide)))
  have hz : gWith (fun G => IsSimpleGroup G) 9240 = 0 := by simp [gWith, he]
  rwa [hz, zero_add, show singleSocleLiftCharge S 9240 8 catalogueAut catalogueCap = 690655175256 by decide +kernel] at h

theorem nonsolvable_order10920_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 10920 ≤ gWith (fun G => IsSimpleGroup G) 10920 + 88043733432 := by
  let S : Finset ℕ := {60, 168, 1092, 1560, 2184}
  have h := linked_prime_socle_lifts (fuel := 8) (by decide : 0 < 10920) (by decide) (by decide)
    S (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show singleSocleLiftCharge S 10920 8 catalogueAut catalogueCap = 88043733432 by decide +kernel] at h

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order9240_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order9240_le

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order10920_le_simple_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order10920_le_simple_add
