module

public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order1232Count
import Erdos1160.Order2200Solvable
import Erdos1160.Order3444Solvable

public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

/-- Each order has just one divisor left by the elementary simple-group tests. -/
@[expose] def knownSimpleExclusionOrders : Finset ℕ := {9024, 10332, 11000, 13536, 16016}

private theorem no_simple_of_known_order (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hns : ¬ Group.IsSolvable H)
    (h : Nat.card H = 4512 ∨ Nat.card H = 3444 ∨ Nat.card H = 2200 ∨ Nat.card H = 1232) : False := by
  rcases h with h | h | h | h
  · have hm : cls H ∈ classesWith (fun G => ¬ Group.IsSolvable G) 4512 := ⟨H, ⟨h, hns⟩, rfl⟩
    have hp : 0 < gWith (fun G => ¬ Group.IsSolvable G) 4512 :=
      (Set.ncard_pos (classesWith_finite _ _)).mpr ⟨_, hm⟩
    rw [inverseFusion_zero_4512] at hp
    contradiction
  · exact hns (isSolvable_of_card_dvd_order3444 H (h ▸ dvd_rfl))
  · exact hns (isSolvable_of_card_dvd_order2200 H (h ▸ dvd_rfl))
  · exact false_of_proper_normal_size (order1232_has_normal_eleven H h) (by decide) (by rw [h]; decide)

private theorem zero_of_known_simple_exclusions {n : ℕ} (hn : 0 < n)
    (hc : ∀ d ∈ socleFactoredDivisors n,
      d = 4512 ∨ d = 3444 ∨ d = 2200 ∨ d = 1232 ∨ impossibleProper d) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    apply hns
    refine isSolvable_of_simple_divisor_orders (n := n) ?_ G hG
    intro H hd hs
    let : IsSimpleGroup H := hs
    by_contra hnH
    rcases hc _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) with h | h | h | h | h
    · exact no_simple_of_known_order H hnH (Or.inl h)
    · exact no_simple_of_known_order H hnH (Or.inr (Or.inl h))
    · exact no_simple_of_known_order H hnH (Or.inr (Or.inr (Or.inl h)))
    · exact no_simple_of_known_order H hnH (Or.inr (Or.inr (Or.inr h)))
    · exact impossibleProper_sound h (sylowNecessary_of_simple H hnH)
  simp [gWith, he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem nonsolvable_zero_of_mem_knownSimpleExclusionOrders {n : ℕ} (hn : n ∈ knownSimpleExclusionOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  simp only [knownSimpleExclusionOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    exact zero_of_known_simple_exclusions (by decide) (by decide +kernel)

/-- The five zero rows may be removed from any nonsolvable subtotal. -/
theorem nonsolvable_sum_sdiff_knownSimpleExclusionOrders (s : Finset ℕ) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) =
      ∑ n ∈ s \ knownSimpleExclusionOrders, gWith (fun G => ¬ Group.IsSolvable G) n := by
  have he := sum_inter_add_sum_sdiff s knownSimpleExclusionOrders (gWith (fun G => ¬ Group.IsSolvable G))
  have hz : (∑ n ∈ s ∩ knownSimpleExclusionOrders, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hm => nonsolvable_zero_of_mem_knownSimpleExclusionOrders (mem_inter.mp hm).2
  simpa only [hz, zero_add] using he.symm

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_sum_sdiff_knownSimpleExclusionOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_sum_sdiff_knownSimpleExclusionOrders
