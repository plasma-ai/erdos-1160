module

public import Erdos1160.CumulativeThirteenRemainingSimpleOrders
public import Erdos1160.Order4320SimpleCount
public import Erdos1160.Order5040SimpleCount

/-!
# The strict cumulative comparison through exponent thirteen
-/

public section

open Finset

namespace Erdos1160

/-- The two final simple-group counts complete the exponent-thirteen residual subtotal. -/
theorem SeedThirteen.residual_sum_le_of_final_simple_counts :
    (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042 := by
  have h5040 : gWith (fun G => IsSimpleGroup G) 5040 ≤ 6085711561766702874886144 := by
    apply (Higman.gWith_le_of_order_cover
      (Q := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) ?_).trans
      gWith_order5040_nonabelian_simple_le
    intro G hG hs
    refine ⟨hs, fun hc => ?_⟩
    let : IsSimpleGroup G := hs
    let : IsMulCommutative G := hc
    have hcomposite : ¬ Nat.Prime 5040 :=
      Nat.not_prime_of_mul_eq (a := 2) (b := 2520) (by decide) (by decide) (by decide)
    exact hcomposite (hG ▸ IsSimpleGroup.prime_card)
  apply SeedThirteen.residual_sum_le_of_remaining_simple_orders
  rw [SeedThirteen.remainingSimpleOrders_eq, sum_insert (by decide : 4320 ∉ ({5040} : Finset ℕ)),
    sum_singleton, gWith_order4320_simple_eq_zero, zero_add]
  exact h5040.trans (by decide +kernel)

/-- The strict cumulative comparison through exponent thirteen. -/
theorem finiteCumulative_fourteen : FiniteCumulative 14 :=
  SeedThirteen.finiteCumulative_fourteen_of_residual SeedThirteen.residual_sum_le_of_final_simple_counts

/-- The strict cumulative comparison at exponent thirteen. -/
theorem cumulative_thirteen_lt_proved : ∑ n ∈ Ico 1 (2 ^ 13), g n < g (2 ^ 13) :=
  finiteCumulative_fourteen 13 (by decide) (by decide)

end Erdos1160

/-- info: 'Erdos1160.cumulative_thirteen_lt_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_thirteen_lt_proved
