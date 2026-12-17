module

public import Erdos1160.RankFiveFourTwoThreeLookup
import all Erdos1160.FourFourTwoEchelonBudget
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The noncentral C4 by C2 cubed Frattini family at order 1024
-/

@[expose] public section

open Finset GroupExtension

namespace Erdos1160.FourTwoThree

local notation "W" => FourFourTwoActionParameters
local instance : Fintype W := inferInstanceAs (Fintype (Fin 6 → ZMod 2))
local instance : DecidableEq W := inferInstanceAs (DecidableEq (Fin 6 → ZMod 2))

private theorem index_one : ∀ a : W, a = 1 ↔ fourFourTwoRowIndex a = 0 := by decide +kernel

private theorem index_mul (a b : W) : fourFourTwoRowIndex (a*b) = fourFourTwoRowIndex a ^^^ fourFourTwoRowIndex b := by
  have h (v : Fin 64) : ∀ b : W, fourFourTwoRowIndex (unpack v * b) = v.val ^^^ fourFourTwoRowIndex b := by
    fin_cases v <;> decide +kernel
  simpa only [unpack_read] using h ⟨fourFourTwoRowIndex a,read_lt _⟩ b

private def squareFactor (m : Bool) (w : Fin 5 → ℕ) (i : Fin 5) := (squareLookup m)[w i]!

private def pairFactor (m : Bool) (w : Fin 5 → ℕ) (i j : Fin 5) :=
  if w i = 0 ∧ w j = 0 ∧ ∃ k, (fixedLookup m)[w k]! ≤ 8 then 8
  else pairLookup[classCount * (normClass m)[w i]! + (normClass m)[w j]!]!

private def fast (m : Bool) (w : Fin 5 → ℕ) :=
  let q := squareFactor m w
  let f := pairFactor m w
  (q 0 * q 1 * q 2 * q 3 * q 4) *
    (f 0 1 * f 0 2 * f 0 3 * f 0 4 * f 1 2 * f 1 3 * f 1 4 * f 2 3 * f 2 4 * f 3 4)

private theorem budget_fast (m : Bool) (w : Fin 5 → W) : wordBudget m w = fast m (fun i => fourFourTwoRowIndex (w i)) := by
  let v (i : Fin 5) := fourFourTwoRowIndex (w i)
  have hq (i : Fin 5) : squareCount m (w i) = squareFactor m v i := squareLookup_eq m (w i)
  have hf (i j : Fin 5) : pairBudget m w i j = pairFactor m v i j := by
    simp only [v,pairBudget,pairFactor,index_one,passiveLookup_eq,pairLookup_eq]
  unfold wordBudget
  simp only [hq,hf]
  exact congrArg₂ (·*·) (prod_five _) (prod_swaps _)

private def sheared (w : Fin 5 → ℕ) (i : Fin 5) : ℕ := if i = 0 then w 0 ^^^ w 1 else w i

private theorem shear_index (w : Fin 5 → W) (i : Fin 5) :
    fourFourTwoRowIndex (binaryRowShear w 0 1 i) = sheared (fun k => fourFourTwoRowIndex (w k)) i := by
  by_cases hi : i = 0
  · subst i
    simp [binaryRowShear,sheared,index_mul]
  · simp [binaryRowShear,sheared,hi]

private def cost (m : Bool) (w : Fin 5 → ℕ) := if admissible m w then fast m (sheared w) else 0

private def other (P : FiniteGrp.{0}) : Prop :=
  ∃ (m : Bool) (c : BinaryEchelonCode 6), admissible m (fun i => fourFourTwoRowIndex (binaryEchelonMark c i)) ∧
    RankFiveAbelianActionChart (fun i => action m (binaryRowShear (binaryEchelonMark c) 0 1 i)) P

private theorem other_le : gWith other 1024 ≤
    ∑ m : Bool, ∑ p : Fin 64, ∑ r : Rows (pivotShape p), cost m (fun i => (vals r i).val) := by
  let I := Bool × ((p : Fin 64) × Rows (pivotShape p))
  let F (v : I) (P : FiniteGrp.{0}) := admissible v.1 (fun i => (vals v.2.2 i).val) ∧
    RankFiveAbelianActionChart (fun i => action v.1 (binaryRowShear (fun j => unpack (vals v.2.2 j)) 0 1 i)) P
  have h := Higman.gWith_le_sum_of_order_cover F (P := other) (n := 1024) (by
    rintro P _ ⟨m,⟨s,f⟩,ha,hc⟩
    have hmask : ∀ t : Finset (Fin 6), ∃ p : Fin 64, pivotShape p = t := by decide +kernel
    obtain ⟨p,rfl⟩ := hmask s
    refine ⟨(m,⟨p,fromCode ⟨_,f⟩⟩),?_,?_⟩
    · simpa only [← unpack_vals,read_unpack] using ha
    · simpa only [unpack_vals] using hc)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_sigma] at h
  refine h.trans (sum_le_sum fun m _ => sum_le_sum fun p _ => sum_le_sum fun r _ => ?_)
  let w (i : Fin 5) := unpack (vals r i)
  by_cases ha : admissible m (fun i => (vals r i).val)
  · rw [cost,ite_eq_left ha]
    have h' := gWith_marked_le m (binaryRowShear w 0 1) 1024
    have hb := Higman.gWith_le_of_order_cover (P := F (m,⟨p,r⟩))
      (Q := RankFiveAbelianActionChart (fun i => action m (binaryRowShear w 0 1 i)))
      (n := 1024) (fun _ _ hp => hp.2)
    simpa only [budget_fast,shear_index,w,read_unpack] using hb.trans h'
  · rw [cost,ite_eq_right ha]
    have hn := Higman.gWith_le_sum_of_order_cover (I := Fin 0) (fun _ _ => False)
      (P := F (m,⟨p,r⟩)) (n := 1024) (fun _ _ h => (ha h.1).elim)
    simpa only [Fin.sum_univ_zero] using hn

private def scalarAdmissible (m : Bool) (a b c d e : ℕ) : Bool :=
  let test (x : ℕ) := x / 8 != 0 &&
    ((a / 8 != 0 && x / 8 != a / 8) || (b / 8 != 0 && x / 8 != b / 8) ||
      (c / 8 != 0 && x / 8 != c / 8) || (d / 8 != 0 && x / 8 != d / 8) || (e / 8 != 0 && x / 8 != e / 8))
  if m then test a || test b || test c || test d || test e else
    decide ((a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 ∧ e < 16) ∧ (1 < a ∨ 1 < b ∨ 1 < c ∨ 1 < d ∨ 1 < e))

private theorem scalarAdmissible_iff (m : Bool) (a b c d e : ℕ) :
    admissible m ![a,b,c,d,e] ↔ scalarAdmissible m a b c d e := by
  cases m <;> simp [admissible,scalarAdmissible,Fin.exists_fin_succ,Fin.forall_fin_succ,or_assoc]

private def fastTuple (m : Bool) (a b c d e : Fin 64) : ℕ :=
  if scalarAdmissible m a.val b.val c.val d.val e.val then
    let a := a.val ^^^ b.val
    let b := b.val
    let c := c.val
    let d := d.val
    let e := e.val
    let q (x : ℕ) := (squareLookup m)[x]!
    let k (x : ℕ) := (normClass m)[x]!
    let h (x : ℕ) := (fixedLookup m)[x]! ≤ 8
    let cap := h a ∨ h b ∨ h c ∨ h d ∨ h e
    let pair (x y : ℕ) := if x = 0 ∧ y = 0 ∧ cap then 8 else pairLookup[classCount * k x + k y]!
    (q a * q b * q c * q d * q e) * (pair a b * pair a c * pair a d * pair a e * pair b c * pair b d *
      pair b e * pair c d * pair c e * pair d e)
  else 0

private theorem fastTuple_eq (m : Bool) (a b c d e : Fin 64) :
    cost m ![a.val,b.val,c.val,d.val,e.val] = fastTuple m a b c d e := by
  unfold cost fastTuple
  by_cases ha : admissible m ![a.val,b.val,c.val,d.val,e.val]
  · rw [ite_eq_left ha,ite_eq_left ((scalarAdmissible_iff m _ _ _ _ _).mp ha)]
    simp only [fast,squareFactor,pairFactor,sheared,Fin.exists_fin_succ,Fin.exists_fin_zero,or_false]
    rfl
  · rw [ite_eq_right ha,ite_eq_right (fun hh => ha ((scalarAdmissible_iff m _ _ _ _ _).mpr hh))]

private noncomputable def shapeCost' (m : Bool) (p : Fin 64) : ℕ :=
  let R := rowChoices (pivotShape p)
  ∑ a ∈ R 0, ∑ b ∈ R 1, ∑ c ∈ R 2, ∑ d ∈ R 3, ∑ e ∈ R 4, fastTuple m a b c d e

private theorem shape_eq' (m : Bool) (p : Fin 64) :
    (∑ r : Rows (pivotShape p), cost m (fun i => (vals r i).val)) = shapeCost' m p := by
  have hv (r : Rows (pivotShape p)) : cost m (fun i => (vals r i).val) =
      fastTuple m r.1.val r.2.1.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val := by
    rw [← fastTuple_eq]
    apply congrArg (cost m)
    funext i
    fin_cases i <;> rfl
  simp only [hv,Rows,Five,Fintype.sum_prod_type,shapeCost']
  simp_rw [← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 0),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 1),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 2),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 3),
    ← Finset.sum_coe_sort (s := rowChoices (pivotShape p) 4)]

private noncomputable def suffix (m : Bool) (p : Fin 64) (a : Fin 64) : ℕ :=
  let R := listedRows p
  ∑ b ∈ R 1, ∑ c ∈ R 2, ∑ d ∈ R 3, ∑ e ∈ R 4, fastTuple m a b c d e

private noncomputable def tableCost' (m : Bool) (p : Fin 64) : ℕ :=
  ∑ a ∈ listedRows p 0, suffix m p a

private theorem table_eq' (m : Bool) (p : Fin 64) : shapeCost' m p = tableCost' m p := by
  simp only [shapeCost',tableCost',suffix,listed_eq]


private def shapeTotals (m : Bool) : Array ℕ :=
  if m then #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1198467674275840, 4658355888979968, 585489941790720, 76003741270016, 1161084278931456, 72567767433216, 703687441776640, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 2396935348551680, 9316711777959936, 888955151056896, 58686433132544, 1787805906763776, 196812581371904, 2251799813685248, 6597069766656, 3177588604272640, 101945343737856, 638816255737856, 36833639530496, 103903848824832, 50577534877696, 562949953421312, 2199023255552, 577930799349760, 319433897672704, 95176475279360, 2559800508416, 147746874982400, 3418793967616, 140737488355328, 8796093022208]
  else #[0, 0, 1125899906842624, 281474976710656, 2251799813685248, 562949953421312, 1125899906842624, 140737488355328, 4503599627370496, 1125899906842624, 2251799813685248, 281474976710656, 4503599627370496, 562949953421312, 1125899906842624, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end Erdos1160.FourTwoThree
