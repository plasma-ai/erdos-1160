module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Binary linear certificates

Each pivot equation is checked as an exclusive-or of the original rows.
A basis of solutions gives a code for any assignment of the free entries.
Only the basis vectors need to be checked against the pivot equations.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160.BinaryPivot

variable {n : ℕ}

/-- The packed row with one nonzero coefficient. -/
def unit (j : Fin n) : ℕ := 2 ^ j.val

/-- Addition of packed binary rows. -/
def xorWords (rows : List ℕ) : ℕ := rows.foldr Nat.xor 0

/-- An entry of a packed binary vector. -/
def bit (word : ℕ) (j : Fin n) : ZMod 2 := if word.testBit j.val then 1 else 0

/-- Evaluate a packed equation on a binary vector. -/
def rowValue (x : Fin n → ZMod 2) (row : ℕ) : ZMod 2 :=
  ∑ j : Fin n, if row.testBit j.val then x j else 0

private theorem add_self_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem value_from_bit (x : ZMod 2) : (if x = 1 then 1 else 0) = x :=
  (by decide +kernel : ∀ x : ZMod 2, (if x = 1 then 1 else 0) = x) x

theorem rowValue_zero (x : Fin n → ZMod 2) : rowValue x 0 = 0 := by
  simp [rowValue]

theorem rowValue_unit (x : Fin n → ZMod 2) (j : Fin n) : rowValue x (unit j) = x j := by
  simp only [rowValue, unit, Nat.testBit_two_pow, decide_eq_true_eq]
  simp_rw [← Fin.ext_iff]
  simp

theorem rowValue_xor (x : Fin n → ZMod 2) (a b : ℕ) :
    rowValue x (a ^^^ b) = rowValue x a + rowValue x b := by
  simp only [rowValue, ← Finset.sum_add_distrib, Nat.testBit_xor]
  apply Finset.sum_congr rfl
  intro j _
  cases a.testBit j.val <;> cases b.testBit j.val <;> simp [add_self_zero]

private theorem rowValue_xorWords (x : Fin n → ZMod 2) (rows : List ℕ) :
    rowValue x (xorWords rows) = (rows.map (rowValue x)).sum := by
  induction rows with
  | nil => simpa only [xorWords, List.foldr_nil, List.map_nil, List.sum_nil] using rowValue_zero x
  | cons row rows ih =>
      change rowValue x (row ^^^ xorWords rows) = rowValue x row + (rows.map (rowValue x)).sum
      rw [rowValue_xor, ih]

private theorem bit_zero (j : Fin n) : bit 0 j = 0 := by simp [bit]

theorem bit_xor (a b : ℕ) (j : Fin n) : bit (a ^^^ b) j = bit a j + bit b j := by
  simp only [bit, Nat.testBit_xor]
  cases a.testBit j.val <;> cases b.testBit j.val <;> simp [add_self_zero]

private theorem rowValue_zero_vector (r : ℕ) :
    rowValue (fun _ : Fin n => 0) r = 0 := by
  simp [rowValue]

private theorem rowValue_add (x y : Fin n → ZMod 2) (r : ℕ) :
    rowValue (fun j => x j + y j) r = rowValue x r + rowValue y r := by
  simp only [rowValue, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

private theorem rowValue_packedSum (codes : List ℕ) (r : ℕ) :
    rowValue (bit (n := n) (xorWords codes)) r =
      (codes.map fun code => rowValue (bit (n := n) code) r).sum := by
  induction codes with
  | nil =>
      change rowValue (bit (n := n) 0) r = 0
      rw [show bit (n := n) 0 = fun _ => 0 from funext bit_zero]
      exact rowValue_zero_vector r
  | cons code codes ih =>
      change rowValue (bit (n := n) (code ^^^ xorWords codes)) r =
        rowValue (bit (n := n) code) r + (codes.map fun code => rowValue (bit (n := n) code) r).sum
      rw [show bit (n := n) (code ^^^ xorWords codes) =
        (fun j => bit code j + bit (xorWords codes) j) from funext (bit_xor code (xorWords codes))]
      rw [rowValue_add, ih]

/-- A pivot equation records its source rows and the remaining free terms. -/
structure Pivot (n : ℕ) where
  sources : List ℕ
  freeTerms : List (Fin n)

/-- The packed row with its pivot and free coefficients. -/
def pivotWord (j : Fin n) (p : Pivot n) : ℕ :=
  unit j ^^^ xorWords (p.freeTerms.map unit)

private theorem rowValue_pivot (x : Fin n → ZMod 2) (j : Fin n) (p : Pivot n) :
    rowValue x (pivotWord j p) = x j + (p.freeTerms.map x).sum := by
  rw [pivotWord, rowValue_xor, rowValue_unit, rowValue_xorWords, List.map_map]
  congr 2
  exact List.map_inj_left.mpr fun k _ => rowValue_unit x k

/-- The free coordinates and pivot equations for a binary linear system. -/
structure Data (n : ℕ) where
  basis : List (Fin n × ℕ)
  pivots : Array (Pivot n)

namespace Data

/-- The column indices of the free coordinates, in assignment bit order. -/
def freeColumns (data : Data n) : List (Fin n) := data.basis.map Prod.fst

/-- The recorded equation for a nonfree column. -/
def pivot (data : Data n) (j : Fin n) : Pivot n :=
  data.pivots[j.val]?.getD ⟨[], []⟩

/-- Form the solution vector prescribed by the free-coordinate assignment. -/
def code (data : Data n) (assignment : ℕ) : ℕ :=
  xorWords (data.basis.mapIdx fun i p => if assignment.testBit i then p.2 else 0)

private theorem xor_choice (x y : Bool) (v a b : ℕ) :
    (if Bool.xor x y then v else 0) ^^^ (a ^^^ b) =
      ((if x then v else 0) ^^^ a) ^^^ ((if y then v else 0) ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, apply_ite (fun word : ℕ => word.testBit j), Nat.zero_testBit]
  cases x <;> cases y <;> cases v.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl

private theorem xorWords_mapIdx_choice (basis : List (Fin n × ℕ)) (start a b : ℕ) :
    xorWords (basis.mapIdx fun i p => if (a ^^^ b).testBit (start + i) then p.2 else 0) =
      xorWords (basis.mapIdx fun i p => if a.testBit (start + i) then p.2 else 0) ^^^
        xorWords (basis.mapIdx fun i p => if b.testBit (start + i) then p.2 else 0) := by
  induction basis generalizing start with
  | nil => simp [xorWords]
  | cons p basis ih =>
      simp only [List.mapIdx_cons, Nat.add_zero, xorWords, List.foldr_cons]
      have hdata := ih (start + 1)
      have hshift (word : ℕ) :
          (fun i (p : Fin n × ℕ) => if word.testBit (start + (i + 1)) then p.2 else 0) =
            (fun i p => if word.testBit (start + 1 + i) then p.2 else 0) := by
        funext i p
        rw [show start + (i + 1) = start + 1 + i by omega]
      rw [hshift (a ^^^ b), hshift a, hshift b]
      change (if (a ^^^ b).testBit start then p.2 else 0) ^^^
        xorWords (basis.mapIdx fun i q => if (a ^^^ b).testBit (start + 1 + i) then q.2 else 0) = _
      rw [hdata, Nat.testBit_xor]
      exact xor_choice _ _ _ _ _

/-- Packed basis evaluation preserves binary addition of assignments. -/
theorem code_xor (data : Data n) (a b : ℕ) :
    data.code (a ^^^ b) = data.code a ^^^ data.code b := by
  simpa only [code, Nat.zero_add] using xorWords_mapIdx_choice data.basis 0 a b

/-- Every encoded vector belongs to any collection closed under binary
addition that contains zero and the basis vectors. -/
theorem code_closed (data : Data n) (P : ℕ → Prop) (hzero : P 0)
    (hxor : ∀ a b, P a → P b → P (a ^^^ b))
    (h : ∀ p ∈ data.basis, P p.2) (k : ℕ) : P (data.code k) := by
  unfold code
  generalize hcodes : (data.basis.mapIdx fun i p => if k.testBit i then p.2 else 0) = codes
  have hm (a : ℕ) (ha : a ∈ codes) : P a := by
    rw [← hcodes] at ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_mapIdx]
    split
    · exact h _ (List.getElem_mem _)
    · exact hzero
  clear hcodes
  induction codes with
  | nil => exact hzero
  | cons a codes ih =>
      exact hxor a (xorWords codes) (hm a (by simp)) (ih fun b hb => hm b (by simp [hb]))

/-- Conditions checked on a concrete elimination certificate. -/
structure Verified (data : Data n) (equation : ℕ → ℕ) : Prop where
  uniqueFree : data.freeColumns.Nodup
  basisFree : ∀ p ∈ data.basis, ∀ j ∈ data.freeColumns,
    bit p.2 j = if p.1 = j then 1 else 0
  pivotSound : ∀ j ∉ data.freeColumns,
    xorWords ((data.pivot j).sources.map equation) = pivotWord j (data.pivot j) ∧
      ∀ k ∈ (data.pivot j).freeTerms, k ∈ data.freeColumns
  basisSolves : ∀ p ∈ data.basis, ∀ j ∉ data.freeColumns,
    bit p.2 j + ((data.pivot j).freeTerms.map (bit p.2)).sum = 0

private theorem lookup_free (basis : List (Fin n × ℕ)) (x : Fin n → ZMod 2) (j : Fin n)
    (hnd : (basis.map Prod.fst).Nodup)
    (hdiag : ∀ p ∈ basis, bit p.2 j = if p.1 = j then 1 else 0) :
    bit (xorWords (basis.map fun p => if x p.1 = 1 then p.2 else 0)) j =
      if j ∈ basis.map Prod.fst then x j else 0 := by
  induction basis with
  | nil => simp [xorWords, bit_zero]
  | cons p basis ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hp := hdiag p (by simp)
      have ht := ih hnd'.2 (fun q hq => hdiag q (by simp [hq]))
      change bit ((if x p.1 = 1 then p.2 else 0) ^^^
        xorWords (basis.map fun q => if x q.1 = 1 then q.2 else 0)) j = _
      rw [bit_xor, ht]
      by_cases h : p.1 = j
      · have hnot : j ∉ basis.map Prod.fst := h ▸ hnd'.1
        simp only [h, ite_true] at hp
        simp only [h, hnot, ite_false, add_zero, List.map_cons, List.mem_cons, true_or]
        rw [apply_ite (fun c => bit c j), hp, bit_zero, value_from_bit, ite_true]
      · have h' : j ≠ p.1 := Ne.symm h
        simp only [h, ite_false] at hp
        simp only [List.map_cons, List.mem_cons, h', false_or]
        rw [apply_ite (fun c => bit c j), hp, bit_zero, ite_self, zero_add]

/-- Pack any assignment to the free entries using the checked basis. -/
theorem match_free (data : Data n)
    (hnd : data.freeColumns.Nodup)
    (hdiag : ∀ p ∈ data.basis, ∀ j ∈ data.freeColumns,
      bit p.2 j = if p.1 = j then 1 else 0)
    (x : Fin n → ZMod 2) :
    ∃ k : Fin (2 ^ data.basis.length), ∀ j ∈ data.freeColumns, x j = bit (data.code k.val) j := by
  let assignment := data.basis.map fun p => decide (x p.1 = 1)
  let packed := BitVec.ofBoolListLE assignment
  let k : Fin (2 ^ data.basis.length) :=
    ⟨packed.toNat, by simpa only [assignment, List.length_map] using packed.isLt⟩
  let chosen := data.basis.map fun p => if x p.1 = 1 then p.2 else 0
  have hchosen :
      (data.basis.mapIdx fun i p => if k.val.testBit i then p.2 else 0) = chosen := by
    apply List.ext_getElem (by simp [chosen])
    intro i ha hb
    have hi : i < assignment.length := by
      simpa only [assignment, List.length_map, List.length_mapIdx] using ha
    simp only [List.getElem_mapIdx, chosen, List.getElem_map]
    have hget : k.val.testBit i = assignment[i] := by
      change packed.getLsbD i = _
      rw [BitVec.getLsbD_ofBoolListLE, ← List.getElem_eq_getD false]
    simpa only [assignment, List.getElem_map, decide_eq_true_eq] using
      congrArg (fun t : Bool => if t then data.basis[i]'(by simpa using ha) |>.2 else 0) hget
  have hcode : data.code k.val = xorWords chosen := by rw [code, hchosen]
  have hfree (j) (hj : j ∈ data.freeColumns) : x j = bit (data.code k.val) j := by
    rw [hcode]
    unfold chosen
    rw [lookup_free _ _ _ hnd (fun p hp => hdiag p hp j hj)]
    simp only [freeColumns] at hj
    rw [ite_eq_left hj]
  exact ⟨k, hfree⟩

/-- The free coordinates of any solution determine one of the certified codes. -/
theorem complete (data : Data n) (equation : ℕ → ℕ) (cert : data.Verified equation)
    (x : Fin n → ZMod 2) (hx : ∀ i, rowValue x (equation i) = 0) :
    ∃ k : Fin (2 ^ data.basis.length), ∀ j, x j = bit (data.code k.val) j := by
  let assignment := data.basis.map fun p => decide (x p.1 = 1)
  let packed := BitVec.ofBoolListLE assignment
  let k : Fin (2 ^ data.basis.length) :=
    ⟨packed.toNat, by simpa only [assignment, List.length_map] using packed.isLt⟩
  let chosen := data.basis.map fun p => if x p.1 = 1 then p.2 else 0
  have hchosen :
      (data.basis.mapIdx fun i p => if k.val.testBit i then p.2 else 0) = chosen := by
    apply List.ext_getElem (by simp [chosen])
    intro i ha hb
    have hi : i < assignment.length := by
      simpa only [assignment, List.length_map, List.length_mapIdx] using ha
    simp only [List.getElem_mapIdx, chosen, List.getElem_map]
    have hget : k.val.testBit i = assignment[i] := by
      change packed.getLsbD i = _
      rw [BitVec.getLsbD_ofBoolListLE, ← List.getElem_eq_getD false]
    simpa only [assignment, List.getElem_map, decide_eq_true_eq] using
      congrArg (fun t : Bool => if t then data.basis[i]'(by simpa using ha) |>.2 else 0) hget
  have hcode : data.code k.val = xorWords chosen := by rw [code, hchosen]
  have hfree (j) (hj : j ∈ data.freeColumns) : x j = bit (data.code k.val) j := by
    rw [hcode]
    unfold chosen
    rw [lookup_free _ _ _ cert.uniqueFree (fun p hp => cert.basisFree p hp j hj)]
    simp only [freeColumns] at hj
    rw [ite_eq_left hj]
  refine ⟨k, fun j => ?_⟩
  by_cases hj : j ∈ data.freeColumns
  · exact hfree j hj
  · obtain ⟨hrow, hsubset⟩ := cert.pivotSound j hj
    have hxzero : rowValue x (pivotWord j (data.pivot j)) = 0 := by
      rw [← hrow, rowValue_xorWords, List.map_map]
      simp [Function.comp_def, hx]
    have hchosenZero (b : ℕ) (hb : b ∈ chosen) :
        rowValue (bit (n := n) b) (pivotWord j (data.pivot j)) = 0 := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      split
      · rw [rowValue_pivot, cert.basisSolves p hp j hj]
      · rw [show bit (n := n) 0 = fun _ => 0 from funext bit_zero]
        exact rowValue_zero_vector _
    have hkzero : rowValue (bit (n := n) (data.code k.val)) (pivotWord j (data.pivot j)) = 0 := by
      rw [hcode, rowValue_packedSum]
      exact List.sum_eq_zero fun _ hc => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
        exact hchosenZero b hb
    rw [rowValue_pivot] at hxzero hkzero
    have htail : (data.pivot j).freeTerms.map x =
        (data.pivot j).freeTerms.map (bit (data.code k.val)) :=
      List.map_inj_left.mpr fun q hq => hfree q (hsubset q hq)
    rw [htail, ← hkzero] at hxzero
    exact add_right_cancel hxzero

end Data

end Erdos1160.BinaryPivot
