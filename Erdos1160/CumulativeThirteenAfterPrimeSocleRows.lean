module

public import Erdos1160.CumulativeThirteenAfter4608
public import Erdos1160.SeedThirteenPrimeSocleRows

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_prime_socle_rows (R : Finset ℕ) (a : ℕ)
    (h : a + (∑ n ∈ R \ primeSocleRows, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1417857962486003721051401678) :
    a + (∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1417857962489201718991266758 := by
  have hsum := nonsolvable_sum_le_after_primeSocleRows R
  omega

/-- Remove the checked prime-socle orders from the remaining even nonsolvable subtotal. -/
theorem finiteCumulative_fourteen_of_after_primeSocleRows
    (h : (∑ n ∈ ((((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680}) \ {4608},
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ (remainingNonsolvableOrders.filter Even) \ primeSocleRows,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1417857962486003721051401678) :
    FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after4608
  exact charge_prime_socle_rows _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after_primeSocleRows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after_primeSocleRows
