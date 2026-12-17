module

public import Erdos1160.FourFourTwoNormLookup
import all Erdos1160.FourFourTwoNormLookup
public import Erdos1160.FourFourTwoResidualCover
import all Erdos1160.FourFourTwoResidualCover

/-!
# Sum of the norm costs over reduced binary action images
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance : Fintype FourFourTwoActionParameters := inferInstanceAs (Fintype (Fin 6 → ZMod 2))
local instance : DecidableEq FourFourTwoActionParameters := inferInstanceAs (DecidableEq (Fin 6 → ZMod 2))

private def rowBudget (m : Bool) (w : Fin 5 → ℕ) : ℕ :=
  (∏ i, (fourFourTwoSquareLookup m)[w i]!) * ∏ p : ElementarySwapPosition (Fin 5),
    fourFourTwoPairLookup[15 * (fourFourTwoNormClass m)[w p.val.1]! + (fourFourTwoNormClass m)[w p.val.2]!]!

private def pivotShape (p : Fin 64) : Finset (Fin 6) :=
  univ.filter fun i => p.val.testBit i.val = true

private def allowedRow (s : Finset (Fin 6)) (i : Fin 5) (v : Fin 64) : Bool :=
  if h : i.val < s.card then
    let a := (s.orderIsoOfFin rfl ⟨i.val,h⟩).val
    decide (∀ j : Fin 6, j = a → v.val.testBit j.val = true) &&
      decide (∀ j : Fin 6, j ≠ a → (j ∈ s ∨ a ≤ j) → v.val.testBit j.val = false)
  else v == 0

private theorem read_lt : ∀ w : FourFourTwoActionParameters, fourFourTwoRowIndex w < 64 := by
  decide +kernel

private theorem read_bit : ∀ (w : FourFourTwoActionParameters) (j : Fin 6),
    (fourFourTwoRowIndex w).testBit j.val = decide (w.toAdd j = 1) := by
  decide +kernel

private theorem read_allowed (c : BinaryEchelonCode 6) (i : Fin 5) :
    allowedRow c.1 i ⟨fourFourTwoRowIndex (binaryEchelonMark c i),read_lt _⟩ = true := by
  unfold allowedRow
  split
  next h =>
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro j rfl
      simp [read_bit,binaryEchelonMark,h,binaryEchelonRow]
    · intro j hj hbad
      have hf : ¬ (j ∉ c.1 ∧ j < (c.1.orderIsoOfFin rfl ⟨i.val,h⟩).val) := by
        rintro ⟨ha,hb⟩
        exact hbad.elim ha hb.not_ge
      rw [read_bit,binaryEchelonMark,dite_eq_left h]
      change decide (binaryEchelonRow c (c.1.orderIsoOfFin rfl ⟨i.val,h⟩) j = 1) = false
      simp only [binaryEchelonRow,ite_eq_right hj,dite_eq_right hf]
      decide
  next h => simp [binaryEchelonMark,h,fourFourTwoRowIndex]

private def rowChoices (s : Finset (Fin 6)) (i : Fin 5) : Finset (Fin 64) :=
  univ.filter (allowedRow s i · = true)

private def unpack (v : Fin 64) : FourFourTwoActionParameters :=
  Multiplicative.ofAdd fun j => if v.val.testBit j.val then 1 else 0

private theorem unpack_read : ∀ w : FourFourTwoActionParameters,
    unpack ⟨fourFourTwoRowIndex w,read_lt w⟩ = w := by
  decide +kernel

private theorem read_unpack : ∀ v : Fin 64, fourFourTwoRowIndex (unpack v) = v.val := by decide +kernel

private abbrev Five (T : Fin 5 → Type) := T 0 × T 1 × T 2 × T 3 × T 4

private abbrev Rows (s : Finset (Fin 6)) := Five (fun i => ↥(rowChoices s i))

private def vals {s : Finset (Fin 6)} (r : Rows s) : Fin 5 → Fin 64 :=
  ![r.1.val,r.2.1.val,r.2.2.1.val,r.2.2.2.1.val,r.2.2.2.2.val]

private def fromCode (c : BinaryEchelonCode 6) : Rows c.1 :=
  let t (i : Fin 5) : ↥(rowChoices c.1 i) :=
    ⟨⟨fourFourTwoRowIndex (binaryEchelonMark c i),read_lt _⟩,mem_filter.mpr ⟨mem_univ _,read_allowed c i⟩⟩
  (t 0,t 1,t 2,t 3,t 4)

private theorem unpack_vals (c : BinaryEchelonCode 6) (i : Fin 5) :
    unpack (vals (fromCode c) i) = binaryEchelonMark c i := by
  fin_cases i <;> exact unpack_read _

private theorem sum_le : gWith RankFiveFourFourTwoKernel 1024 ≤
    ∑ m : Bool, ∑ p : Fin 64, ∑ r : Rows (pivotShape p), rowBudget m (fun i => (vals r i).val) := by
  let T := Bool × ((p : Fin 64) × Rows (pivotShape p))
  let F (v : T) := RankFiveAbelianActionChart fun i => fourFourTwoAction v.1 (unpack (vals v.2.2 i))
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankFiveFourFourTwoKernel) (n := 1024) (by
    intro P hP hp
    obtain ⟨m,⟨s,f⟩,hc⟩ := cover hP hp
    have hmask : ∀ t : Finset (Fin 6), ∃ p : Fin 64, pivotShape p = t := by decide +kernel
    obtain ⟨p,rfl⟩ := hmask s
    refine ⟨(m,⟨p,fromCode ⟨_,f⟩⟩),?_⟩
    simpa only [F,unpack_vals] using hc)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_sigma] at h
  apply h.trans
  apply sum_le_sum
  intro m _
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro r _
  have hw := gWith_fourFourTwoWord_le m (fun i => unpack (vals r i)) 1024
  simpa only [F,rowBudget,fourFourTwoWordBudget,fourFourTwoSquareLookup_eq,fourFourTwoPairLookup_eq,read_unpack] using hw

private def fastCost (m : Bool) (a b c d e : Fin 64) : ℕ :=
  let q (i : Fin 64) := (fourFourTwoSquareLookup m)[i.val]!
  let g (i : Fin 64) := (fourFourTwoNormClass m)[i.val]!
  let w (i j : ℕ) := fourFourTwoPairLookup[15*i+j]!
  let x := g a
  let y := g b
  let z := g c
  let u := g d
  let v := g e
  q a * q b * q c * q d * q e *
    (w x y * w x z * w x u * w x v * w y z * w y u * w y v * w z u * w z v * w u v)

private theorem prod_swaps (f : Fin 5 → Fin 5 → ℕ) :
    (∏ p : ElementarySwapPosition (Fin 5), f p.val.1 p.val.2) =
      f 0 1 * f 0 2 * f 0 3 * f 0 4 * f 1 2 * f 1 3 * f 1 4 * f 2 3 * f 2 4 * f 3 4 := by
  let q (i j : Fin 5) (h : i < j) : ElementarySwapPosition (Fin 5) := ⟨(i,j),h⟩
  have hu : (univ : Finset (ElementarySwapPosition (Fin 5))) =
    {q 0 1 (by decide), q 0 2 (by decide), q 0 3 (by decide), q 0 4 (by decide),
     q 1 2 (by decide), q 1 3 (by decide), q 1 4 (by decide), q 2 3 (by decide),
     q 2 4 (by decide), q 3 4 (by decide)} := by decide
  rw [hu]
  simp [q]
  ac_rfl

private theorem prod_five (f : Fin 5 → ℕ) :
    (∏ i, f i) = f 0 * f 1 * f 2 * f 3 * f 4 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change f 0 * (f 1 * (f 2 * (f 3 * f 4))) = _
  ac_rfl

private theorem budget_eq {s : Finset (Fin 6)} (m : Bool) (r : Rows s) :
    rowBudget m (fun i => (vals r i).val) =
      fastCost m r.1.val r.2.1.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val := by
  let w := vals r
  let q (i : Fin 5) := (fourFourTwoSquareLookup m)[(w i).val]!
  let k (i : Fin 5) := (fourFourTwoNormClass m)[(w i).val]!
  let f (i j : Fin 5) := fourFourTwoPairLookup[15*k i + k j]!
  exact congrArg₂ (·*·) (prod_five q) (prod_swaps f)

private def shapeCost (m : Bool) (p : Fin 64) : ℕ :=
  let R := rowChoices (pivotShape p)
  ∑ a ∈ R 0, ∑ b ∈ R 1, ∑ c ∈ R 2, ∑ d ∈ R 3, ∑ e ∈ R 4, fastCost m a b c d e

private theorem shape_eq (m : Bool) (p : Fin 64) :
    (∑ r : Rows (pivotShape p), rowBudget m (fun i => (vals r i).val)) = shapeCost m p := by
  simp only [budget_eq,Rows,Five,Fintype.sum_prod_type,shapeCost]
  simp_rw [← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 0),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 1),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 2),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 3),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 4)]

private def rowSets : Array (Finset (Fin 64)) := #[
  {0},
  {1},
  {2,3},
  {2},
  {4,5,6,7},
  {4,6},
  {4,5},
  {4},
  {8,9,10,11,12,13,14,15},
  {8,10,12,14},
  {8,9,12,13},
  {8,12},
  {8,9,10,11},
  {8,10},
  {8,9},
  {8},
  {16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31},
  {16,18,20,22,24,26,28,30},
  {16,17,20,21,24,25,28,29},
  {16,20,24,28},
  {16,17,18,19,24,25,26,27},
  {16,18,24,26},
  {16,17,24,25},
  {16,24},
  {16,17,18,19,20,21,22,23},
  {16,18,20,22},
  {16,17,20,21},
  {16,20},
  {16,17,18,19},
  {16,18},
  {16,17},
  {16},
  {32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63},
  {32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62},
  {32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61},
  {32,36,40,44,48,52,56,60},
  {32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59},
  {32,34,40,42,48,50,56,58},
  {32,33,40,41,48,49,56,57},
  {32,40,48,56},
  {32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55},
  {32,34,36,38,48,50,52,54},
  {32,33,36,37,48,49,52,53},
  {32,36,48,52},
  {32,33,34,35,48,49,50,51},
  {32,34,48,50},
  {32,33,48,49},
  {32,48},
  {32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47},
  {32,34,36,38,40,42,44,46},
  {32,33,36,37,40,41,44,45},
  {32,36,40,44},
  {32,33,34,35,40,41,42,43},
  {32,34,40,42},
  {32,33,40,41},
  {32,40},
  {32,33,34,35,36,37,38,39},
  {32,34,36,38},
  {32,33,36,37},
  {32,36},
  {32,33,34,35},
  {32,34},
  {32,33}]

private def rowSetLabels : Array ℕ := #[
  0,0,0,0,0,
  1,0,0,0,0,
  2,0,0,0,0,
  1,3,0,0,0,
  4,0,0,0,0,
  1,5,0,0,0,
  2,6,0,0,0,
  1,3,7,0,0,
  8,0,0,0,0,
  1,9,0,0,0,
  2,10,0,0,0,
  1,3,11,0,0,
  4,12,0,0,0,
  1,5,13,0,0,
  2,6,14,0,0,
  1,3,7,15,0,
  16,0,0,0,0,
  1,17,0,0,0,
  2,18,0,0,0,
  1,3,19,0,0,
  4,20,0,0,0,
  1,5,21,0,0,
  2,6,22,0,0,
  1,3,7,23,0,
  8,24,0,0,0,
  1,9,25,0,0,
  2,10,26,0,0,
  1,3,11,27,0,
  4,12,28,0,0,
  1,5,13,29,0,
  2,6,14,30,0,
  1,3,7,15,31,
  32,0,0,0,0,
  1,33,0,0,0,
  2,34,0,0,0,
  1,3,35,0,0,
  4,36,0,0,0,
  1,5,37,0,0,
  2,6,38,0,0,
  1,3,7,39,0,
  8,40,0,0,0,
  1,9,41,0,0,
  2,10,42,0,0,
  1,3,11,43,0,
  4,12,44,0,0,
  1,5,13,45,0,
  2,6,14,46,0,
  1,3,7,15,47,
  16,48,0,0,0,
  1,17,49,0,0,
  2,18,50,0,0,
  1,3,19,51,0,
  4,20,52,0,0,
  1,5,21,53,0,
  2,6,22,54,0,
  1,3,7,23,55,
  8,24,56,0,0,
  1,9,25,57,0,
  2,10,26,58,0,
  1,3,11,27,59,
  4,12,28,60,0,
  1,5,13,29,61,
  2,6,14,30,62,
  1,3,7,15,31]

private def listedRows (p : Fin 64) (i : Fin 5) : Finset (Fin 64) :=
  rowSets[rowSetLabels[5*p.val+i.val]!]!

private def pivotList (s : Finset (Fin 6)) := (List.finRange 6).filter (· ∈ s)

private theorem sort_eq (s : Finset (Fin 6)) : s.sort = pivotList s := by
  apply s.sortedLT_sort.eq_of_mem_iff
  · exact ((List.sortedLT_finRange 6).pairwise.filter _).sortedLT
  · simp [pivotList]

private def listedAllowed (p : Fin 64) (i : Fin 5) (v : Fin 64) : Bool :=
  let s := pivotShape p
  if i.val < s.card then
    let a := (pivotList s)[i.val]!
    decide (∀ j : Fin 6, j = a → v.val.testBit j.val = true) &&
      decide (∀ j : Fin 6, j ≠ a → (j ∈ s ∨ a ≤ j) → v.val.testBit j.val = false)
  else v == 0

private theorem listedAllowed_eq (p : Fin 64) (i : Fin 5) (v : Fin 64) :
    allowedRow (pivotShape p) i v = listedAllowed p i v := by
  unfold allowedRow listedAllowed
  split
  next h =>
    rw [ite_eq_left h,← sort_eq,Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply]
    simp [h]
  next h => rw [ite_eq_right h]

set_option maxRecDepth 20000 in
private theorem finite_rows : ∀ (p : Fin 64) (i : Fin 5),
    univ.filter (listedAllowed p i · = true) = listedRows p i := by decide +kernel

private theorem listed_eq (p : Fin 64) (i : Fin 5) : rowChoices (pivotShape p) i = listedRows p i := by
  simpa only [rowChoices,listedAllowed_eq] using finite_rows p i

private def tableCost (m : Bool) (p : Fin 64) : ℕ :=
  let R := listedRows p
  ∑ a ∈ R 0, ∑ b ∈ R 1, ∑ c ∈ R 2, ∑ d ∈ R 3, ∑ e ∈ R 4, fastCost m a b c d e

private theorem table_eq (m : Bool) (p : Fin 64) : shapeCost m p = tableCost m p := by
  simp only [shapeCost,tableCost,listed_eq]

set_option maxRecDepth 20000 in
private theorem sum_eq : (∑ m : Bool, ∑ p : Fin 64, tableCost m p) = 24351081588850688 := by
  decide +kernel

theorem gWith_rankFiveFourFourTwoKernel_le : gWith RankFiveFourFourTwoKernel 1024 ≤ 24351081588850688 := by
  simpa only [shape_eq,table_eq,sum_eq] using sum_le

end Erdos1160

/-- info: 'Erdos1160.gWith_rankFiveFourFourTwoKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveFourFourTwoKernel_le
