module

public import Erdos1160.PrimeSquareDistance
public import Erdos1160.IntervalMixedBound

/-! # Simple groups with a shared subgroup of order seven -/

@[expose] public section

namespace Erdos1160.SylowPartners

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem seven_le {n d b : ℕ} (hn : n = 7 ^ 2 * (n / 49))
    (hm : ¬ 7 ∣ n / 49) (hm₁ : 1 < n / 49) (hs : n ≤ (7 * (7 + 1)) ^ 2 * d)
    (ht : DistanceTest n 7 (n / 49) d) (h : gWith (Admits d) n ≤ b) :
    gWith (fun G => IsSimpleGroup G) n ≤ b := by
  refine (Higman.gWith_le_of_order_cover ?_).trans h
  intro G hG hi
  let : IsSimpleGroup G := hi
  exact ⟨hi, embedding_of_distance_test (by decide : Nat.Prime 7) hG hn hm hm₁ hs ht⟩

theorem staged35280 : gWith (fun G => IsSimpleGroup G) 35280 ≤ 2 ^ 58 := by
  refine seven_le (d := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 2) (r := 7) (e := 15) (f := 0)
    (c := 0) (by decide +kernel) ?_
  exact degree_zero (by decide)

theorem staged42336 : gWith (fun G => IsSimpleGroup G) 42336 ≤ 2 ^ 187 := by
  refine seven_le (d := 36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 3) (r := 2) (e := 36) (f := 18)
    (c := 2 ^ 74) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 2) (r := 7) (e := 18) (f := 15)
    (c := 2 ^ 57) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 3) (r := 3) (e := 15) (f := 0)
    (c := 0) (by decide +kernel) ?_
  exact degree_zero (by decide)

theorem staged70560 : gWith (fun G => IsSimpleGroup G) 70560 ≤ 2 ^ 120 := by
  refine seven_le (d := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 3) (r := 5) (e := 23) (f := 19)
    (c := 2 ^ 84) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 3) (r := 7) (e := 19) (f := 0)
    (c := 0) (by decide +kernel) ?_
  exact degree_zero (by decide)

end Erdos1160.SylowPartners

/-- info: 'Erdos1160.SylowPartners.staged35280' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.staged35280

/-- info: 'Erdos1160.SylowPartners.staged42336' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.staged42336

/-- info: 'Erdos1160.SylowPartners.staged70560' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.staged70560
