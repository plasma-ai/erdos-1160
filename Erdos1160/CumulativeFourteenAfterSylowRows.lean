module

public import Erdos1160.CumulativeFourteenAfterChiefOrders
public import Erdos1160.SeedFourteenSmallSocleRows

public section

open Finset

namespace Erdos1160.SeedFourteen

@[expose] def smallSocleOrders : Finset ℕ :=
  {8232, 8568, 8700, 8736, 9120, 9180, 10140, 10440, 10560, 11040, 11400, 12540, 12936, 13464, 13920, 14196, 14280, 14520, 14580, 15000, 15300, 15456, 15624, 15660, 15912}

private def smallSocleCap : ℕ → ℕ
  | 8232 => 664116600000
  | 8568 => 102381225408
  | 8700 => 612000
  | 8736 => 363037704560640
  | 9120 => 67918061568
  | 9180 => 1853280
  | 10140 => 608460
  | 10440 => 102879504
  | 10560 => 186474544552979202048
  | 11040 => 28600688640
  | 11400 => 78451200
  | 12540 => 543600
  | 12936 => 4978713600
  | 13464 => 101918210688
  | 13920 => 56622882816
  | 14196 => 5280912
  | 14280 => 874483200
  | 14520 => 7584384584280
  | 14580 => 163336900216329279828
  | 15000 => 33752193750195000
  | 15300 => 61776000
  | 15456 => 4574672191488
  | 15624 => 463014720
  | 15660 => 2242080
  | 15912 => 101918210688
  | _ => 0

theorem smallSocleOrders_sum_le :
    (∑ n ∈ smallSocleOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 349845573289866351648 := by
  calc
    _ ≤ ∑ n ∈ smallSocleOrders, smallSocleCap n := by
      apply sum_le_sum
      intro n hn
      simp only [smallSocleOrders, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nonsolvable_socle_8232
      · exact nonsolvable_socle_8568
      · exact nonsolvable_socle_8700
      · exact nonsolvable_socle_8736
      · exact nonsolvable_socle_9120
      · exact nonsolvable_socle_9180
      · exact nonsolvable_socle_10140
      · exact nonsolvable_socle_10440
      · exact nonsolvable_socle_10560
      · exact nonsolvable_socle_11040
      · exact nonsolvable_socle_11400
      · exact nonsolvable_socle_12540
      · exact nonsolvable_socle_12936
      · exact nonsolvable_socle_13464
      · exact nonsolvable_socle_13920
      · exact nonsolvable_socle_14196
      · exact nonsolvable_socle_14280
      · exact nonsolvable_socle_14520
      · exact nonsolvable_socle_14580
      · exact nonsolvable_socle_15000
      · exact nonsolvable_socle_15300
      · exact nonsolvable_socle_15456
      · exact nonsolvable_socle_15624
      · exact nonsolvable_socle_15660
      · exact nonsolvable_socle_15912
    _ = _ := by decide +kernel

private theorem after_sylow_budget (s : Finset ℕ) (v : ℕ)
    (h : 2 * (v + ∑ n ∈ (s \ excludedSylowOrders) \ smallSocleOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 10046689690683979476917107227684148758) :
    2 * (v + ∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 10046689690683980176608253807416852054 := by
  rw [nonsolvable_sum_sdiff_excludedSylowOrders s]
  let t := s \ excludedSylowOrders
  let f := gWith (fun G => ¬ Group.IsSolvable G)
  have hs := sum_inter_add_sum_sdiff t smallSocleOrders f
  have hc := (sum_le_sum_of_subset (f := f)
    (inter_subset_right : t ∩ smallSocleOrders ⊆ smallSocleOrders)).trans smallSocleOrders_sum_le
  change 2 * (v + ∑ n ∈ t \ smallSocleOrders, f n) ≤ _ at h
  change 2 * (v + ∑ n ∈ t, f n) ≤ _
  omega

/-- The weighted comparison after the zero rows and the radical quotient lifts. -/
theorem finiteCumulative_fifteen_of_after_sylow_rows
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (h₁₄ : 2 * ((∑ n ∈ (solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders,
      gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ ((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ 10046689690683979476917107227684148758) : FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_after_chief_orders hprev (after_sylow_budget _ _ h₁₄)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_sylow_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_sylow_rows
