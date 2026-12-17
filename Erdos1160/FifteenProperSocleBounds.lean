module

public import Erdos1160.FifteenProperSocleChecks0
public import Erdos1160.FifteenProperSocleChecks1
public import Erdos1160.FifteenProperSocleChecks2
public import Erdos1160.FifteenProperSocleChecks3
public import Erdos1160.FifteenProperSocleChecks4
public import Erdos1160.FifteenProperSocleChecks5
public import Erdos1160.FifteenProperSocleChecks6
public import Erdos1160.FifteenProperSocleChecks7
public import Erdos1160.FifteenProperSocleChecks8

/-! # The contribution of proper simple socles at exponent fifteen -/

@[expose] public section

open Finset Erdos1160.SeedFourteen Erdos1160.FiniteRange

namespace Erdos1160.SeedFifteen

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem proper_socle_check {n : ℕ} (hn : n ∈ fifteenCandidates) : ProperSocleCheck n := by
  have hc : ∀ n ∈ fifteenCandidateList, ∃ i ∈ range 36, n ∈ properSocleBlock i := by
    decide +kernel
  obtain ⟨i, hi, h⟩ := hc n (List.mem_toFinset.mp hn)
  rw [mem_range] at hi
  interval_cases i
  · exact proper_socle_block_0 n h
  · exact proper_socle_block_1 n h
  · exact proper_socle_block_2 n h
  · exact proper_socle_block_3 n h
  · exact proper_socle_block_4 n h
  · exact proper_socle_block_5 n h
  · exact proper_socle_block_6 n h
  · exact proper_socle_block_7 n h
  · exact proper_socle_block_8 n h
  · exact proper_socle_block_9 n h
  · exact proper_socle_block_10 n h
  · exact proper_socle_block_11 n h
  · exact proper_socle_block_12 n h
  · exact proper_socle_block_13 n h
  · exact proper_socle_block_14 n h
  · exact proper_socle_block_15 n h
  · exact proper_socle_block_16 n h
  · exact proper_socle_block_17 n h
  · exact proper_socle_block_18 n h
  · exact proper_socle_block_19 n h
  · exact proper_socle_block_20 n h
  · exact proper_socle_block_21 n h
  · exact proper_socle_block_22 n h
  · exact proper_socle_block_23 n h
  · exact proper_socle_block_24 n h
  · exact proper_socle_block_25 n h
  · exact proper_socle_block_26 n h
  · exact proper_socle_block_27 n h
  · exact proper_socle_block_28 n h
  · exact proper_socle_block_29 n h
  · exact proper_socle_block_30 n h
  · exact proper_socle_block_31 n h
  · exact proper_socle_block_32 n h
  · exact proper_socle_block_33 n h
  · exact proper_socle_block_34 n h
  · exact proper_socle_block_35 n h

/-- The only count left at a candidate order is the number of simple groups of
that same order. The remaining terms account for every proper simple socle. -/
theorem single_socle_le_simple_add_proper_cap {n : ℕ} (hn : n ∈ fifteenCandidates)
    (hp : n ∉ fifteenPaidNonsolvableOrders) :
    gWith HasSimpleRadicalSocle n ≤ gWith (fun G => IsSimpleGroup G) n + properSocleCap n :=
  single_socle_le_simple_add_cap hn hp (proper_socle_check hn)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.single_socle_le_simple_add_proper_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.single_socle_le_simple_add_proper_cap
