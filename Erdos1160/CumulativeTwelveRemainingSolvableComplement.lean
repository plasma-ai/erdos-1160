module

public import Erdos1160.CumulativeTwelveResidualOrderCoverage0
public import Erdos1160.CumulativeTwelveResidualOrderCoverage1
public import Erdos1160.CumulativeTwelveResidualOrderCoverage2
public import Erdos1160.CumulativeTwelveResidualOrderCoverage3
public import Erdos1160.CumulativeTwelveResidualOrderCoverage4
public import Erdos1160.CumulativeTwelveResidualOrderCoverage5
public import Erdos1160.CumulativeTwelveResidualOrderCoverage6
public import Erdos1160.CumulativeTwelveResidualOrderCoverage7
public import Erdos1160.Classes

import all Erdos1160.CumulativeTwelveRemainingSolvableSubtotal
import Mathlib.Tactic.FinCases

/-!
# The solvable subtotal and nonsolvable complement at exponent twelve
-/

public section

open Finset

namespace Erdos1160

private theorem table_mem_in_block (q : Fin 8) (j : Fin 256)
    (h : 2048 + 256 * (q : ℕ) + (j : ℕ) ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders) :
    2048 + 256 * (q : ℕ) + (j : ℕ) ∈ cumulativeTwelveRemainingOrderTable := by
  fin_cases q
  · exact cumulativeTwelveRemainingOrderTable_mem_block0 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block1 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block2 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block3 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block4 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block5 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block6 j h
  · exact cumulativeTwelveRemainingOrderTable_mem_block7 j h

/-- Every order still in the exponent-twelve budget appears in the explicit table. -/
theorem finiteSeedTwelveAfterTwiceSixtyPrimeOrders_subset_table :
    finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := finiteSeedTwelveAfterTwiceSixtyPrimeOrders_bounds hn
  let q : Fin 8 := ⟨(n - 2048) / 256, by omega⟩
  let j : Fin 256 := ⟨(n - 2048) % 256, Nat.mod_lt _ (by decide)⟩
  have heq : 2048 + 256 * (q : ℕ) + (j : ℕ) = n := by
    dsimp only [q, j]
    have h := Nat.mod_add_div (n - 2048) 256
    omega
  exact heq ▸ table_mem_in_block q j (heq.symm ▸ hn)

/-- The explicit order table has 36 entries. -/
theorem cumulativeTwelveRemainingOrderTable_card : cumulativeTwelveRemainingOrderTable.card = 36 := by
  decide +kernel

/-- The solvable part of the remaining exponent-twelve subtotal. -/
theorem finiteSeedTwelve_remaining_solvable_subtotal_le :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, gWith (fun E => Group.IsSolvable E) n) ≤
      18129667322933560670 :=
  (sum_le_sum_of_subset finiteSeedTwelveAfterTwiceSixtyPrimeOrders_subset_table).trans
    cumulative_twelve_remaining_order_table_solvable_subtotal_le

private theorem sum_g_le_of_solvable_and_nonsolvable (s : Finset ℕ) {A B : ℕ}
    (hsolv : (∑ n ∈ s, gWith (fun E => Group.IsSolvable E) n) ≤ A)
    (hnonsolv : (∑ n ∈ s, gWith (fun E => ¬ Group.IsSolvable E) n) ≤ B) :
    (∑ n ∈ s, g n) ≤ A + B := by
  simp_rw [g_eq_solvable_add_nonsolvable, sum_add_distrib]
  exact Nat.add_le_add hsolv hnonsolv

/-- The remaining exponent-twelve subtotal follows from the nonsolvable complement. -/
theorem finiteSeedTwelve_sum_le_of_nonsolvable_complement
    (h : (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders,
      gWith (fun E => ¬ Group.IsSolvable E) n) ≤ 188449180487884932697) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n) ≤ 206578847810818493367 :=
  (sum_g_le_of_solvable_and_nonsolvable _ finiteSeedTwelve_remaining_solvable_subtotal_le h).trans_eq
    (by decide)

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_nonsolvable_complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_nonsolvable_complement
