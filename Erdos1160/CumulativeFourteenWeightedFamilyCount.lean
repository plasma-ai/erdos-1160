module

public import Erdos1160.CumulativeFourteenStructuralResidual
import all Erdos1160.CumulativeFourteenPrimeResidual
import all Erdos1160.CumulativeFourteenStructuralResidual
import all Erdos1160.CumulativeThirteenPrimeResidual

public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

/-- The preceding residual count bounds the complete prefix with its predecessor removed. -/
theorem preceding_without_predecessor_le
    (h : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042) :
    cumulativeWithoutPredecessor 13 ≤ 28878910465856192383146065017 := by
  have hu := SeedThirteen.partition_cap SeedThirteen.residual_subset_upper SeedThirteen.regular_sum h
  have hn := SeedThirteen.nonpower_subtotal
  have hd := two_mul_cumulativeWithoutPredecessor_le_nonpower (m := 13) (by decide)
  omega

private theorem weighted_budget {w u z f e c : ℕ}
    (hw : w ≤ 28878910465856192383146065017)
    (hu : u ≤ 28318103800752091203247 + (580066773459635948289679413154414592 + f))
    (hz : 2 * z ≤ c) (hf : 2 * f + c ≤ 16209200935654439874247374091948613344)
    (he : e = w + z + u) : e ≤ 8684667270165794669373359594365989528 := by omega

/-- The order-12288 family pays for twice the preceding dyadic order. -/
theorem finiteCumulative_fifteen_of_weighted_families (hprev : FiniteCumulative 14)
    (hprefix : cumulativeWithoutPredecessor 13 ≤ 28878910465856192383146065017)
    (h : 2 * ((∑ n ∈ solvableResidual, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n)) + g 12288 ≤
      16209200935654439874247374091948613344) : FiniteCumulative 15 := by
  have hz : (∑ n ∈ residual \ nonsolvableResidual, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hm => excluded_nonsolvable_zero hm
  have hres := family_counts_le residual solvableResidual nonsolvableResidual
    (filter_subset _ _) (filter_subset _ _) _ small_solvable_sum hz
  have hu := SeedThirteen.partition_cap (filter_subset _ upper : residual ⊆ upper) regular_sum hres
  have hthree := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 12) (by decide)
  have hstep := cumulativeWithoutPredecessor_succ (m := 13) (by decide)
  change 2 * g 4096 ≤ g 12288 at hthree
  rw [show (2 : ℕ) ^ 13 + 1 = 8193 by decide, show (2 : ℕ) ^ (13 + 1) = 16384 by decide,
    show (2 : ℕ) ^ (13 - 1) = 4096 by decide, ← upper, show 13 + 1 = 14 by decide] at hstep
  have hbound := weighted_budget hprefix hu hthree h hstep
  intro m hlo hhi
  by_cases hm : m = 14
  · subst m
    exact cumulative_lt_of_without_predecessor_lt (by decide) (hbound.trans_lt Higman.g_order16384_disjoint_gap_gt)
  · exact hprev m hlo (by omega)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_weighted_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_weighted_families
