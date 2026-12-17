module

public import Erdos1160.BinaryPivotCertificate

import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary echelon certificates

Each step adds one input equation to a selection of previously derived rows.
The least nonzero bit is the pivot, so agreement on the free coordinates
extends to all coordinates in decreasing order.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160.BinaryEchelon

open BinaryPivot

variable {n : ℕ}

/-- The source equation, prior row indices, and result of one elimination step. -/
structure Step (n : ℕ) where
  column : Fin n
  equation : ℕ
  sources : List ℕ
  word : ℕ

def expectedWord (equation : ℕ → ℕ) (prior : Array ℕ) (step : Step n) : ℕ :=
  equation step.equation ^^^ xorWords (step.sources.map fun i => prior[i]?.getD 0)

def checkRows (equation : ℕ → ℕ) (prior : Array ℕ) : List (Step n) → Bool
  | [] => true
  | step :: rest =>
      (step.word == expectedWord equation prior step) &&
        checkRows equation (prior.push step.word) rest

def columnMask (columns : List (Fin n)) : ℕ :=
  (columns.map unit).foldr (· ||| ·) 0

def bitParity (n : ℕ) (word : ℕ) : Bool :=
  match n with
  | 0 => false
  | n + 1 => word.testBit 0 ^^ bitParity n (word >>> 1)

def checkBasis (data : Data n) (steps : List (Step n)) : Bool :=
  decide data.freeColumns.Nodup && data.basis.all fun p =>
    (data.freeColumns.all fun j => p.2.testBit j.val == (p.1 == j)) &&
      steps.all fun step => !bitParity n (p.2 &&& step.word)

def checkColumns (data : Data n) (steps : List (Step n)) : Bool :=
  (columnMask (data.freeColumns ++ steps.map Step.column) == 2 ^ n - 1) &&
    steps.all fun step =>
      step.word.testBit step.column.val && (step.word % unit step.column == 0)

/-- Check row derivations, pivot coverage, and the basis of the solution space. -/
def check (basis : List (Fin n × ℕ)) (steps : List (Step n)) (equation : ℕ → ℕ) : Bool :=
  let data : Data n := ⟨basis, #[]⟩
  checkRows equation #[] steps && checkColumns data steps && checkBasis data steps

private theorem rowValue_xorWords' (x : Fin n → ZMod 2) (rows : List ℕ) :
    rowValue x (xorWords rows) = (rows.map (rowValue x)).sum := by
  induction rows with
  | nil => exact rowValue_zero x
  | cons row rows ih =>
      change rowValue x (row ^^^ xorWords rows) = rowValue x row + (rows.map (rowValue x)).sum
      rw [rowValue_xor, ih]

private theorem zero_of_checkRows (x : Fin n → ZMod 2) (equation : ℕ → ℕ)
    (hx : ∀ i, rowValue x (equation i) = 0) (prior : Array ℕ)
    (hp : ∀ word ∈ prior, rowValue x word = 0) (steps : List (Step n))
    (hc : checkRows equation prior steps = true) :
    ∀ step ∈ steps, rowValue x step.word = 0 := by
  induction steps generalizing prior with
  | nil => simp
  | cons step steps ih =>
      simp only [checkRows, Bool.and_eq_true, beq_iff_eq] at hc
      have hz : rowValue x step.word = 0 := by
        rw [hc.1, expectedWord, rowValue_xor, hx, zero_add, rowValue_xorWords', List.map_map]
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        change rowValue x (prior[i]?.getD 0) = 0
        cases hi : prior[i]? with
        | none => exact rowValue_zero x
        | some w => exact hp w (Array.mem_of_getElem? hi)
      have hnext : ∀ w ∈ prior.push step.word, rowValue x w = 0 := by
        intro w hw
        rw [Array.mem_push] at hw
        exact hw.elim (hp w) (fun h => h ▸ hz)
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hz
      · exact ih (prior.push step.word) hnext hc.2 s hs

private theorem columnMask_bit (columns : List (Fin n)) (j : Fin n) :
    (columnMask columns).testBit j.val = true ↔ j ∈ columns := by
  induction columns with
  | nil => simp [columnMask]
  | cons k columns ih =>
      change (unit k ||| columnMask columns).testBit j.val = true ↔ j ∈ k :: columns
      rw [Nat.testBit_or, Bool.or_eq_true, ih, unit, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
      simp [Fin.ext_iff, eq_comm]

private theorem binaryBit_xor (a b : Bool) :
    (if a ^^ b then (1 : ZMod 2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- The dot product of packed rows is the parity of their common bits. -/
theorem rowValue_bit (a b : ℕ) :
    rowValue (bit (n := n) a) b = if bitParity n (a &&& b) then 1 else 0 := by
  induction n generalizing a b with
  | zero => simp [rowValue, bitParity]
  | succ n ih =>
      rw [rowValue, Fin.sum_univ_succ]
      have htail : (∑ i : Fin n, if b.testBit i.succ.val then bit a i.succ else 0) =
          rowValue (bit (n := n) (a >>> 1)) (b >>> 1) := by
        unfold rowValue
        apply Finset.sum_congr rfl
        intro j _
        simp [bit, Nat.testBit_shiftRight, Nat.add_comm]
      rw [htail, ih, bitParity, binaryBit_xor, Nat.shiftRight_and_distrib, Nat.testBit_and]
      change (if b.testBit 0 then (if a.testBit 0 then (1 : ZMod 2) else 0) else 0) + _ = _
      cases a.testBit 0 <;> cases b.testBit 0 <;> rfl

private theorem bitParity_zero (n : ℕ) : bitParity n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitParity, ih]

private theorem bit_basis_closed (data : Data n) (step : Step n)
    (hb : ∀ p ∈ data.basis, bitParity n (p.2 &&& step.word) = false) (k : ℕ) :
    rowValue (bit (n := n) (data.code k)) step.word = 0 := by
  apply data.code_closed (fun z => rowValue (bit (n := n) z) step.word = 0) _ _ _ k
  · simp [rowValue_bit, bitParity_zero]
  · intro a b ha hb
    have h : rowValue (bit (n := n) (a ^^^ b)) step.word =
        rowValue (bit (n := n) a) step.word + rowValue (bit (n := n) b) step.word := by
      simp only [rowValue, bit_xor, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    rw [h, ha, hb, add_zero]
  · intro p hp
    rw [rowValue_bit, hb p hp]
    rfl

private theorem agrees_of_triangular (data : Data n) (steps : List (Step n))
    (hcov : ∀ j ∉ data.freeColumns, ∃ step ∈ steps, step.column = j)
    (htri : ∀ step ∈ steps, step.word.testBit step.column.val = true ∧
      step.word % unit step.column = 0) (x y : Fin n → ZMod 2)
    (hx : ∀ step ∈ steps, rowValue x step.word = 0)
    (hy : ∀ step ∈ steps, rowValue y step.word = 0)
    (hfree : ∀ j ∈ data.freeColumns, x j = y j) : ∀ j, x j = y j := by
  suffices h : ∀ m, ∀ j : Fin n, n - j.val = m → x j = y j by
    exact fun j => h _ j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro j hj
      by_cases hfreej : j ∈ data.freeColumns
      · exact hfree j hfreej
      obtain ⟨step, hs, hsj⟩ := hcov j hfreej
      have hbit : step.word.testBit j.val = true := hsj ▸ (htri step hs).1
      have hmod : step.word % 2 ^ j.val = 0 := hsj ▸ (htri step hs).2
      have hbefore (q : Fin n) (hq : q.val < j.val) : step.word.testBit q.val = false := by
        have h := congrArg (fun a : ℕ => a.testBit q.val) hmod
        simpa [Nat.testBit_mod_two_pow, hq] using h
      have ht : (∑ q ∈ Finset.univ.erase j, if step.word.testBit q.val then x q else 0) =
          (∑ q ∈ Finset.univ.erase j, if step.word.testBit q.val then y q else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hne := Finset.ne_of_mem_erase hq
        by_cases hqj : q.val < j.val
        · simp [hbefore q hqj]
        · have hlt : n - q.val < m := by
            have hv : q.val ≠ j.val := fun h => hne (Fin.ext h)
            have := q.isLt
            omega
          rw [ih (n - q.val) hlt q rfl]
      have hsplit (f : Fin n → ZMod 2) (hf : rowValue f step.word = 0) :
          (∑ q ∈ Finset.univ.erase j, if step.word.testBit q.val then f q else 0) + f j = 0 := by
        have he := Finset.sum_erase_add (s := Finset.univ)
          (fun q : Fin n => if step.word.testBit q.val then f q else 0) (Finset.mem_univ j)
        change _ = rowValue f step.word at he
        rw [hbit, hf] at he
        exact he.trans rfl
      have ex := hsplit x (hx step hs)
      have ey := hsplit y (hy step hs)
      rw [ht] at ex
      exact add_left_cancel (ex.trans ey.symm)

/-- Every common zero of the input equations has the code for a free assignment. -/
theorem complete (basis : List (Fin n × ℕ)) (steps : List (Step n)) (equation : ℕ → ℕ)
    (hc : check basis steps equation = true)
    (x : Fin n → ZMod 2) (hx : ∀ i, rowValue x (equation i) = 0) :
    ∃ k : Fin (2 ^ basis.length), ∀ j, x j = bit ((Data.mk basis #[]).code k.val) j := by
  let data : Data n := ⟨basis, #[]⟩
  change (checkRows equation #[] steps && checkColumns data steps && checkBasis data steps) = true at hc
  simp only [Bool.and_eq_true, checkColumns, checkBasis, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hrows, hmask, htri⟩, hnodup, hbasis⟩
  have hcov (j : Fin n) (hj : j ∉ data.freeColumns) : ∃ step ∈ steps, step.column = j := by
    have hb : (columnMask (data.freeColumns ++ steps.map Step.column)).testBit j.val = true := by
      rw [hmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact j.isLt
    have hm := (columnMask_bit (data.freeColumns ++ steps.map Step.column) j).mp hb
    exact List.mem_map.mp ((List.mem_append.mp hm).resolve_left hj)
  have hbfree (p : Fin n × ℕ) (hp : p ∈ data.basis) (j : Fin n) (hj : j ∈ data.freeColumns) :
      bit p.2 j = if p.1 = j then 1 else 0 := by
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hbasis p hp)).1
    have he := beq_iff_eq.mp (List.all_eq_true.mp h j hj)
    simp [bit, he]
  obtain ⟨k, hk⟩ := data.match_free hnodup hbfree x
  refine ⟨k, agrees_of_triangular data steps hcov ?_ x (bit (data.code k.val)) ?_ ?_ hk⟩
  · intro s hs
    simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp htri s hs
  · exact zero_of_checkRows x equation hx #[] (by simp) steps hrows
  · intro s hs
    refine bit_basis_closed data s (fun p hp => ?_) k.val
    have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hbasis p hp)).2
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hh s hs

end Erdos1160.BinaryEchelon

/-- info: 'Erdos1160.BinaryEchelon.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryEchelon.complete
