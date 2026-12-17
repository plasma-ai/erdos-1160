module

public import Erdos1160.RankFourChildKeyAggregation
public import Erdos1160.RankFourChildCheckedWeights
import Erdos1160.ParentBarTermCertificates
import Erdos1160.ParentBarGeometricChecks

@[expose] public section

open Finset

namespace Erdos1160.RankFourChildKeys

/-- The relation dimension bound for each nonzero assignment, read from its checked key planes. -/
def planeDimensions (j : Fin 68) : List ℕ :=
  ((List.range' 1 (2 ^ width j - 1)).map fun a => width j + (planeCount (planes j) a).log2 - 1)

/-- Each pair gives a relation dimension bound and the number of assignments with that bound. -/
def dimensionHistogram (j : Fin 68) : List (ℕ × ℕ) := #[
  [(8, 397), (9, 97), (10, 16), (11, 1)],
  [(9, 925), (10, 74), (11, 21), (12, 3)],
  [(8, 405), (9, 92), (10, 14)],
  [(8, 394), (9, 102), (10, 14), (11, 1)],
  [(8, 414), (9, 74), (10, 23)],
  [(8, 407), (9, 88), (10, 16)],
  [(10, 1909), (11, 117), (12, 18), (13, 3)],
  [(9, 917), (10, 92), (11, 14)],
  [(8, 400), (9, 84), (10, 20), (11, 6), (12, 1)],
  [(8, 394), (9, 96), (10, 16), (11, 5)],
  [(8, 415), (9, 72), (10, 24)],
  [(9, 927), (10, 72), (11, 20), (12, 4)],
  [(8, 405), (9, 92), (10, 14)],
  [(8, 408), (9, 86), (10, 17)],
  [(8, 417), (9, 68), (10, 26)],
  [(8, 411), (9, 80), (10, 20)],
  [(8, 408), (9, 79), (10, 18), (11, 6)],
  [(8, 396), (9, 97), (10, 14), (11, 4)],
  [(8, 401), (9, 83), (10, 22), (11, 5)],
  [(8, 401), (9, 88), (10, 18), (11, 4)],
  [(8, 405), (9, 92), (10, 14)],
  [(9, 918), (10, 86), (11, 17), (12, 2)],
  [(8, 384), (9, 108), (10, 14), (11, 4), (12, 1)],
  [(8, 411), (9, 80), (10, 20)],
  [(8, 405), (9, 92), (10, 14)],
  [(9, 929), (10, 60), (11, 30), (12, 4)],
  [(8, 405), (9, 92), (10, 14)],
  [(8, 408), (9, 86), (10, 17)],
  [(10, 1902), (11, 129), (12, 13), (13, 3)],
  [(8, 406), (9, 90), (10, 15)],
  [(8, 410), (9, 82), (10, 19)],
  [(9, 916), (10, 88), (11, 18), (12, 1)],
  [(7, 148), (8, 78), (9, 26), (10, 3)],
  [(7, 146), (8, 84), (9, 24), (10, 1)],
  [(7, 149), (8, 86), (9, 19), (10, 1)],
  [(7, 149), (8, 82), (9, 21), (10, 3)],
  [(7, 146), (8, 94), (9, 15)],
  [(7, 146), (8, 84), (9, 24), (10, 1)],
  [(7, 148), (8, 92), (9, 15)],
  [(7, 146), (8, 97), (9, 12)],
  [(7, 151), (8, 78), (9, 23), (10, 3)],
  [(8, 407), (9, 88), (10, 16)],
  [(7, 152), (8, 80), (9, 22), (10, 1)],
  [(7, 145), (8, 98), (9, 12)],
  [(7, 150), (8, 84), (9, 20), (10, 1)],
  [(7, 150), (8, 90), (9, 15)],
  [(7, 141), (8, 108), (9, 6)],
  [(7, 132), (8, 108), (9, 7), (10, 8)],
  [(8, 384), (9, 112), (10, 12), (11, 3)],
  [(7, 144), (8, 102), (9, 9)],
  [(7, 140), (8, 100), (9, 12), (10, 3)],
  [(8, 404), (9, 94), (10, 13)],
  [(7, 149), (8, 88), (9, 18)],
  [(7, 144), (8, 84), (9, 19), (10, 8)],
  [(8, 410), (9, 78), (10, 17), (11, 6)],
  [(8, 407), (9, 88), (10, 16)],
  [(7, 130), (8, 84), (9, 38), (10, 3)],
  [(7, 144), (8, 102), (9, 9)],
  [(7, 146), (8, 97), (9, 12)],
  [(7, 146), (8, 87), (9, 22)],
  [(7, 150), (8, 90), (9, 15)],
  [(7, 135), (8, 120)],
  [(8, 398), (9, 106), (10, 7)],
  [(8, 388), (9, 114), (10, 8), (11, 1)],
  [(8, 401), (9, 100), (10, 10)],
  [(8, 398), (9, 106), (10, 7)],
  [(9, 910), (10, 106), (11, 7)],
  [(9, 908), (10, 96), (11, 18), (12, 1)]
][j.val]!

private def expand (h : List (ℕ × ℕ)) : List ℕ :=
  h.flatMap fun p => List.replicate p.2 p.1

private def groupByDimension : List ℕ → List ℕ → List ℕ
  | [], l => l
  | n :: ns, l => l.filter (· == n) ++ groupByDimension ns (l.filter (fun x => !(x == n)))

private theorem groupByDimension_perm (ns l : List ℕ) : (groupByDimension ns l).Perm l := by
  induction ns generalizing l with
  | nil => exact List.Perm.refl _
  | cons n ns ih =>
    exact (List.Perm.append_left _ (ih _)).trans (List.filter_append_perm (· == n) l)

private def HistogramMatches (j : Fin 68) : Prop :=
  groupByDimension [7, 8, 9, 10, 11, 12, 13] (planeDimensions j) = expand (dimensionHistogram j)

private instance (j : Fin 68) : Decidable (HistogramMatches j) := inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem matches00 : HistogramMatches 0 := by decide +kernel
private theorem matches01 : HistogramMatches 1 := by decide +kernel
private theorem matches02 : HistogramMatches 2 := by decide +kernel
private theorem matches03 : HistogramMatches 3 := by decide +kernel
private theorem matches04 : HistogramMatches 4 := by decide +kernel
private theorem matches05 : HistogramMatches 5 := by decide +kernel
private theorem matches06 : HistogramMatches 6 := by decide +kernel
private theorem matches07 : HistogramMatches 7 := by decide +kernel
private theorem matches08 : HistogramMatches 8 := by decide +kernel
private theorem matches09 : HistogramMatches 9 := by decide +kernel
private theorem matches10 : HistogramMatches 10 := by decide +kernel
private theorem matches11 : HistogramMatches 11 := by decide +kernel
private theorem matches12 : HistogramMatches 12 := by decide +kernel
private theorem matches13 : HistogramMatches 13 := by decide +kernel
private theorem matches14 : HistogramMatches 14 := by decide +kernel
private theorem matches15 : HistogramMatches 15 := by decide +kernel
private theorem matches16 : HistogramMatches 16 := by decide +kernel
private theorem matches17 : HistogramMatches 17 := by decide +kernel
private theorem matches18 : HistogramMatches 18 := by decide +kernel
private theorem matches19 : HistogramMatches 19 := by decide +kernel
private theorem matches20 : HistogramMatches 20 := by decide +kernel
private theorem matches21 : HistogramMatches 21 := by decide +kernel
private theorem matches22 : HistogramMatches 22 := by decide +kernel
private theorem matches23 : HistogramMatches 23 := by decide +kernel
private theorem matches24 : HistogramMatches 24 := by decide +kernel
private theorem matches25 : HistogramMatches 25 := by decide +kernel
private theorem matches26 : HistogramMatches 26 := by decide +kernel
private theorem matches27 : HistogramMatches 27 := by decide +kernel
private theorem matches28 : HistogramMatches 28 := by decide +kernel
private theorem matches29 : HistogramMatches 29 := by decide +kernel
private theorem matches30 : HistogramMatches 30 := by decide +kernel
private theorem matches31 : HistogramMatches 31 := by decide +kernel
private theorem matches32 : HistogramMatches 32 := by decide +kernel
private theorem matches33 : HistogramMatches 33 := by decide +kernel
private theorem matches34 : HistogramMatches 34 := by decide +kernel
private theorem matches35 : HistogramMatches 35 := by decide +kernel
private theorem matches36 : HistogramMatches 36 := by decide +kernel
private theorem matches37 : HistogramMatches 37 := by decide +kernel
private theorem matches38 : HistogramMatches 38 := by decide +kernel
private theorem matches39 : HistogramMatches 39 := by decide +kernel
private theorem matches40 : HistogramMatches 40 := by decide +kernel
private theorem matches41 : HistogramMatches 41 := by decide +kernel
private theorem matches42 : HistogramMatches 42 := by decide +kernel
private theorem matches43 : HistogramMatches 43 := by decide +kernel
private theorem matches44 : HistogramMatches 44 := by decide +kernel
private theorem matches45 : HistogramMatches 45 := by decide +kernel
private theorem matches46 : HistogramMatches 46 := by decide +kernel
private theorem matches47 : HistogramMatches 47 := by decide +kernel
private theorem matches48 : HistogramMatches 48 := by decide +kernel
private theorem matches49 : HistogramMatches 49 := by decide +kernel
private theorem matches50 : HistogramMatches 50 := by decide +kernel
private theorem matches51 : HistogramMatches 51 := by decide +kernel
private theorem matches52 : HistogramMatches 52 := by decide +kernel
private theorem matches53 : HistogramMatches 53 := by decide +kernel
private theorem matches54 : HistogramMatches 54 := by decide +kernel
private theorem matches55 : HistogramMatches 55 := by decide +kernel
private theorem matches56 : HistogramMatches 56 := by decide +kernel
private theorem matches57 : HistogramMatches 57 := by decide +kernel
private theorem matches58 : HistogramMatches 58 := by decide +kernel
private theorem matches59 : HistogramMatches 59 := by decide +kernel
private theorem matches60 : HistogramMatches 60 := by decide +kernel
private theorem matches61 : HistogramMatches 61 := by decide +kernel
private theorem matches62 : HistogramMatches 62 := by decide +kernel
private theorem matches63 : HistogramMatches 63 := by decide +kernel
private theorem matches64 : HistogramMatches 64 := by decide +kernel
private theorem matches65 : HistogramMatches 65 := by decide +kernel
private theorem matches66 : HistogramMatches 66 := by decide +kernel
private theorem matches67 : HistogramMatches 67 := by decide +kernel

private theorem histogram_matches (j : Fin 68) : HistogramMatches j := by
  fin_cases j
  · exact matches00
  · exact matches01
  · exact matches02
  · exact matches03
  · exact matches04
  · exact matches05
  · exact matches06
  · exact matches07
  · exact matches08
  · exact matches09
  · exact matches10
  · exact matches11
  · exact matches12
  · exact matches13
  · exact matches14
  · exact matches15
  · exact matches16
  · exact matches17
  · exact matches18
  · exact matches19
  · exact matches20
  · exact matches21
  · exact matches22
  · exact matches23
  · exact matches24
  · exact matches25
  · exact matches26
  · exact matches27
  · exact matches28
  · exact matches29
  · exact matches30
  · exact matches31
  · exact matches32
  · exact matches33
  · exact matches34
  · exact matches35
  · exact matches36
  · exact matches37
  · exact matches38
  · exact matches39
  · exact matches40
  · exact matches41
  · exact matches42
  · exact matches43
  · exact matches44
  · exact matches45
  · exact matches46
  · exact matches47
  · exact matches48
  · exact matches49
  · exact matches50
  · exact matches51
  · exact matches52
  · exact matches53
  · exact matches54
  · exact matches55
  · exact matches56
  · exact matches57
  · exact matches58
  · exact matches59
  · exact matches60
  · exact matches61
  · exact matches62
  · exact matches63
  · exact matches64
  · exact matches65
  · exact matches66
  · exact matches67

private theorem plane_count_eq (j : Fin 68) (a : ℕ) (ha : a < 2 ^ width j) :
    feasibleKeyCount (width j) (rows j) a = planeCount (planes j) a := by
  apply List.countP_congr
  intro k hk
  let i : Fin 32 := ⟨k, List.mem_range.mp hk⟩
  rw [show (planes j)[k]! = keyPlane (width j) (rows j) k from (all_weights_checked j).1 i,
    keyPlane_bit (width j) (rows j) a ha i]

private theorem sum_expand (h : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    ((expand h).map f).sum = (h.map (fun p => p.2 * f p.1)).sum := by
  induction h with
  | nil => rfl
  | cons p l ih =>
    simp only [expand, List.flatMap_cons, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate_nat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- Every remaining depth uses the same checked counts of nonzero assignments. -/
theorem depthTotal_eq_histogram (t : ℕ) (j : Fin 68) :
    depthTotal t (width j) (rows j) =
      ((dimensionHistogram j).map (fun p => p.2 * rankFourDepthWeight t p.1)).sum := by
  have he : depthTotal t (width j) (rows j) = ((planeDimensions j).map (rankFourDepthWeight t)).sum := by
    apply congrArg List.sum
    rw [planeDimensions, List.map_map]
    apply List.map_congr_left
    intro a ha
    have hl := List.mem_range'_1.mp ha
    have hp := Nat.two_pow_pos (width j)
    simp only [dimension, Function.comp_apply, plane_count_eq j a (by omega)]
  have hp : (planeDimensions j).Perm (expand (dimensionHistogram j)) := by
    have h := (groupByDimension_perm [7, 8, 9, 10, 11, 12, 13] (planeDimensions j)).symm
    have he : groupByDimension [7, 8, 9, 10, 11, 12, 13] (planeDimensions j) = expand (dimensionHistogram j) := histogram_matches j
    rwa [he] at h
  exact he.trans (((hp.map _).sum_eq).trans (sum_expand _ _))

/-- Bound every rank-four descendant depth by the histogram of the actual marked-root certificates. -/
theorem rank_four_le_depth_histogram (t : ℕ) :
    gWith (fun P => Group.rank P = 4) (2 ^ (6 + (t + 1))) ≤
      ∑ j : Fin 68, ((dimensionHistogram j).map (fun p => p.2 * rankFourDepthWeight t p.1)).sum := by
  apply rank_four_le_of_root_budgets_at_depth t
  intro j h
  exact (root_budget_le_depthTotal t
    (CentralChild.actual_child_dimension_of_certified_terms CentralChild.parentBar_rootTermsCertified) j h).trans_eq
    (depthTotal_eq_histogram t j)

/-- At depth three the histogram recovers the checked order-1024 count. -/
theorem rank_four_depth_three_regression :
    (∑ j : Fin 68, ((dimensionHistogram j).map (fun p => p.2 * rankFourDepthWeight 3 p.1)).sum) =
      71603384066506752 := by decide +kernel

end Erdos1160.RankFourChildKeys

namespace Erdos1160

/-- The rank-four descendants of order 2048 from the 68 marked roots. -/
theorem order2048_rank_four_le_depth_histogram :
    gWith (fun P => Group.rank P = 4) 2048 ≤ 915618242869006891483136 :=
  (RankFourChildKeys.rank_four_le_depth_histogram 4).trans_eq (by decide +kernel)

/-- The rank-four descendants of order 4096 from the 68 marked roots. -/
theorem order4096_rank_four_le_depth_histogram :
    gWith (fun P => Group.rank P = 4) 4096 ≤ 328229049645847177870151730069504 :=
  (RankFourChildKeys.rank_four_le_depth_histogram 5).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order4096_rank_four_le_depth_histogram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order4096_rank_four_le_depth_histogram
