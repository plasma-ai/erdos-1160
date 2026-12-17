module

public import Erdos1160.CumulativeThirteenAfterMarkedActions
public import Erdos1160.SeedThirteenSimpleLedger
public import Erdos1160.Order4536Simple
public import Erdos1160.Order4928Simple
public import Erdos1160.Order5148Solvable
public import Erdos1160.Order5460Simple
public import Erdos1160.Order5472Solvable
public import Erdos1160.Order5616SimpleCount
public import Erdos1160.Order5760SimpleCount
public import Erdos1160.Order5940SimpleCount
public import Erdos1160.Order6048SimpleCount
public import Erdos1160.Order6300SimpleCount
public import Erdos1160.Order6336SimpleObstruction
public import Erdos1160.Order6480SimpleCount
public import Erdos1160.Order6600SimpleObstruction
public import Erdos1160.Order6720SimpleCount
public import Erdos1160.Order6804SimpleCount
public import Erdos1160.Order6864Simple
public import Erdos1160.Order7200SimpleCount
public import Erdos1160.Order7488Solvable
public import Erdos1160.Order7560SevenGenerator
public import Erdos1160.Order7800SimpleCount
public import Erdos1160.Order7920SimpleCount
public import Erdos1160.Order8064SimpleCount
public import Erdos1160.Order8100SimpleCount
public import Erdos1160.Order8160Simple
import all Erdos1160.CumulativeThirteenAfterTransfer
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def radicalFreeOrdersWithSimpleFactors : Finset ℕ :=
  remainingRadicalFreeAfterMarkedActions \ {5472}

def countedSimpleOrders : Finset ℕ :=
  {4536, 4928, 5148, 5460, 5616, 5760, 5940, 6048, 6300, 6336, 6480, 6600, 6720, 6804, 6864,
    7200, 7488, 7560, 7800, 7920, 8064, 8100, 8160}

/-- The simple orders that still contribute to the exponent-thirteen count. -/
def remainingSimpleOrders : Finset ℕ :=
  (remainingRadicalFreeAfterMarkedActions \ {5472}) \ countedSimpleOrders

theorem remainingSimpleOrders_eq : remainingSimpleOrders = {4320, 5040} := by decide +kernel

theorem card_remainingSimpleOrders : remainingSimpleOrders.card = 2 := by
  rw [remainingSimpleOrders_eq]
  decide +kernel

private theorem radicalFreeOrdersWithSimpleFactors_subset :
    radicalFreeOrdersWithSimpleFactors ⊆ simpleAmbientOrders := by decide +kernel

private theorem radical_free_order5472_eq_zero : gWith (fun G => solvableRadical G = ⊥) 5472 = 0 := by
  have h := Higman.gWith_le_of_order_cover
    (P := fun G => solvableRadical G = ⊥) (Q := fun G => ¬ Group.IsSolvable G)
    (n := 5472) fun G hG hR => nonsolvable_of_radical_free (G := G) (by rw [hG]; decide) hR
  rw [gWith_order5472_nonsolvable_eq_zero] at h
  exact Nat.eq_zero_of_le_zero h

private theorem nonsolvable_of_simple_of_not_prime {G : FiniteGrp.{0}} [IsSimpleGroup G] {n : ℕ}
    (hG : Nat.card G = n) (hn : ¬ n.Prime) : ¬ Group.IsSolvable G := by
  intro hs
  let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact hn (hG ▸ IsSimpleGroup.prime_card)

private def countedSimpleCap : ℕ → ℕ
  | 4536 => 7160910155660613253120
  | 5616 => 390145172402821632
  | 5760 => 5648944627190568517632000
  | 5940 => 24535299769344000000
  | 6048 => 783557504099590347725722140
  | 6300 => 748650358271961417600
  | 6480 => 65601161591939568337526784
  | 6720 => 46009701534740225458176000
  | 6804 => 213458046676875
  | 7200 => 25141503019537458118656
  | 7560 => 2822326781995470563573760
  | 7800 => 92072952308311883758080000
  | 7920 => 7817067140941934611391250
  | 8064 => 3800997510231307918694400
  | 8100 => 17815005420160063192200720
  | _ => 0

set_option maxRecDepth 8192 in
private theorem simple_count_le_countedSimpleCap {n : ℕ} (hn : n ∈ countedSimpleOrders) :
    gWith (fun G => IsSimpleGroup G) n ≤ countedSimpleCap n := by
  simp only [countedSimpleOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply (Higman.gWith_le_of_order_cover (Q := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) ?_).trans
      gWith_order4536_nonabelian_simple_le
    intro G hG hi
    let : IsSimpleGroup G := hi
    have hn := nonsolvable_of_simple_of_not_prime hG (by decide +kernel)
    exact ⟨hi, fun hc => hn (IsSimpleGroup.comm_iff_isSolvable.mp hc.is_comm.comm)⟩
  · apply (Higman.gWith_le_of_order_cover (Q := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) ?_).trans
      gWith_order4928_nonabelian_simple_eq_zero.le
    intro G hG hi
    let : IsSimpleGroup G := hi
    have hn := nonsolvable_of_simple_of_not_prime hG (by decide +kernel)
    exact ⟨hi, fun hc => hn (IsSimpleGroup.comm_iff_isSolvable.mp hc.is_comm.comm)⟩
  · apply (Higman.gWith_le_of_order_cover (Q := fun G => ¬ Group.IsSolvable G) ?_).trans
      gWith_order5148_nonsolvable_eq_zero.le
    intro G hG hi
    let : IsSimpleGroup G := hi
    exact nonsolvable_of_simple_of_not_prime hG (by decide +kernel)
  · apply (Higman.gWith_le_of_order_cover (Q := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) ?_).trans
      gWith_order5460_nonabelian_simple_eq_zero.le
    intro G hG hi
    let : IsSimpleGroup G := hi
    have hn := nonsolvable_of_simple_of_not_prime hG (by decide +kernel)
    exact ⟨hi, fun hc => hn (IsSimpleGroup.comm_iff_isSolvable.mp hc.is_comm.comm)⟩
  · apply (Higman.gWith_le_of_order_cover (Q := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) ?_).trans
      gWith_order5616_nonabelian_simple_le
    intro G hG hi
    let : IsSimpleGroup G := hi
    have hn := nonsolvable_of_simple_of_not_prime hG (by decide +kernel)
    exact ⟨hi, fun hc => hn (IsSimpleGroup.comm_iff_isSolvable.mp hc.is_comm.comm)⟩
  · exact gWith_order5760_simple_le
  · exact gWith_order5940_simple_le
  · exact gWith_order6048_simple_le
  · exact gWith_order6300_simple_le
  · exact gWith_order6336_simple_eq_zero.le
  · exact gWith_order6480_simple_le
  · exact gWith_order6600_simple_eq_zero.le
  · exact gWith_order6720_simple_le
  · exact gWith_order6804_simple_le
  · exact gWith_order6864_simple_eq_zero.le
  · exact gWith_order7200_simple_le
  · apply (Higman.gWith_le_of_order_cover (Q := fun G => ¬ Group.IsSolvable G) ?_).trans
      gWith_order7488_nonsolvable_eq_zero.le
    intro G hG hi
    let : IsSimpleGroup G := hi
    exact nonsolvable_of_simple_of_not_prime hG (by decide +kernel)
  · exact Order7560.simple_count_le
  · exact gWith_order7800_simple_le
  · exact gWith_order7920_simple_le
  · exact gWith_order8064_simple_le
  · exact gWith_order8100_simple_le
  · exact gWith_order8160_simple_eq_zero.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The exponent-thirteen ledger reduces to the sum over the remaining simple orders. -/
theorem residual_sum_le_of_remaining_simple_orders
    (h : (∑ n ∈ remainingSimpleOrders, gWith (fun G => IsSimpleGroup G) n) ≤
      153116340659871307434925137) :
    (∑ n ∈ residual, g n) ≤ 9626303488418783419313522042 := by
  let rf := gWith (fun G => solvableRadical G = ⊥)
  let simple := gWith (fun G => IsSimpleGroup G)
  have hrf := remove_bounded_orders remainingRadicalFreeAfterMarkedActions {5472} rf (fun _ => 0) (by
    intro n hn
    obtain rfl := mem_singleton.mp hn
    exact radical_free_order5472_eq_zero.le)
  simp only [sum_singleton, Nat.add_zero] at hrf
  change (∑ n ∈ remainingRadicalFreeAfterMarkedActions, rf n) ≤
    ∑ n ∈ radicalFreeOrdersWithSimpleFactors, rf n at hrf
  have hsocle := radical_free_sum_le_simple_add_of_all_subsets _ radicalFreeOrdersWithSimpleFactors_subset
  have hcount := remove_bounded_orders radicalFreeOrdersWithSimpleFactors countedSimpleOrders simple countedSimpleCap
    (fun _ hn => simple_count_le_countedSimpleCap hn)
  have hcap : ∑ n ∈ countedSimpleOrders, countedSimpleCap n = 1025178737004293239909284937 := by decide +kernel
  rw [hcap] at hcount
  change (∑ n ∈ radicalFreeOrdersWithSimpleFactors, simple n) ≤
    (∑ n ∈ remainingSimpleOrders, simple n) + 1025178737004293239909284937 at hcount
  have htotal : (∑ n ∈ radicalFreeOrdersWithSimpleFactors, simple n) ≤
      153116340659871307434925137 + 1025178737004293239909284937 :=
    hcount.trans (Nat.add_le_add_right h _)
  apply residual_sum_le_of_marked_actions
  exact (hrf.trans (hsocle.trans (Nat.add_le_add_right htotal _))).trans_eq (by decide)

theorem finiteCumulative_fourteen_of_two_simple_orders
    (h : gWith (fun G => IsSimpleGroup G) 4320 + gWith (fun G => IsSimpleGroup G) 5040 ≤
      153116340659871307434925137) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_residual
  apply residual_sum_le_of_remaining_simple_orders
  simpa only [remainingSimpleOrders_eq, sum_insert (by decide : 4320 ∉ ({5040} : Finset ℕ)),
    sum_singleton] using h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.residual_sum_le_of_remaining_simple_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.residual_sum_le_of_remaining_simple_orders

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_two_simple_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_two_simple_orders
