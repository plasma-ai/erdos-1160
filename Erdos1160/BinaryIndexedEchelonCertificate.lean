module

public import Erdos1160.BinaryEchelonCertificate
import all Erdos1160.BinaryEchelonCertificate

/-!
# Indexed binary echelon rows

A certificate can read source words from the stored steps. Checking that
the source indices precede the current step makes those reads sound.
-/

@[expose] public section

namespace Erdos1160.BinaryEchelon

open BinaryPivot

variable {n : ℕ}

/-- The expected word reads earlier rows directly from the certificate. -/
def expectedWordIndexed (equation : ℕ → ℕ) (step : ℕ → Step n) (j : ℕ) : ℕ :=
  equation (step j).equation ^^^ xorWords ((step j).sources.map fun i => (step i).word)

/-- Check that every source is earlier, then check the row equation. -/
def checkStepIndexed (equation : ℕ → ℕ) (step : ℕ → Step n) (j : ℕ) : Bool :=
  ((step j).sources.all fun i => i < j) && ((step j).word == expectedWordIndexed equation step j)

/-- Check the stored equations without building an array of prior words. -/
def checkRowsIndexed (equation : ℕ → ℕ) (step : ℕ → Step n) (count : ℕ) : Bool :=
  (List.range count).all (checkStepIndexed equation step)

private theorem checkStepIndexed_spec {equation : ℕ → ℕ} {step : ℕ → Step n} {j : ℕ}
    (h : checkStepIndexed equation step j = true) :
    (∀ i ∈ (step j).sources, i < j) ∧ (step j).word = expectedWordIndexed equation step j := by
  simp only [checkStepIndexed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

/-- Every indexed row vanishes on a solution of the source equations. -/
theorem rowValue_zero_of_checkRowsIndexed {equation : ℕ → ℕ} {step : ℕ → Step n} {count : ℕ}
    (h : checkRowsIndexed equation step count = true)
    (x : Fin n → ZMod 2) (hx : ∀ i, rowValue x (equation i) = 0) :
    ∀ j < count, rowValue x (step j).word = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      obtain ⟨hbefore, hword⟩ := checkStepIndexed_spec
        (List.all_eq_true.mp h j (List.mem_range.mpr hj))
      rw [hword, expectedWordIndexed, rowValue_xor, hx, zero_add, rowValue_xorWords', List.map_map]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact ih i (hbefore i hi) ((hbefore i hi).trans hj)

private theorem checkRows_of_indexed_suffix (equation : ℕ → ℕ) (step : ℕ → Step n)
    (count start : ℕ) (prior : Array ℕ) (hsize : prior.size = start)
    (hprior : ∀ (i : ℕ) (hi : i < prior.size), prior[i] = (step i).word)
    (hcheck : ∀ i < start + count, checkStepIndexed equation step i = true) :
    checkRows equation prior ((List.range' start count).map step) = true := by
  induction count generalizing start prior with
  | zero => rfl
  | succ count ih =>
      rw [List.range'_succ, List.map_cons, checkRows, Bool.and_eq_true, beq_iff_eq]
      obtain ⟨hbefore, hword⟩ := checkStepIndexed_spec (hcheck start (by omega))
      constructor
      · rw [hword, expectedWordIndexed, expectedWord]
        congr 2
        apply List.map_inj_left.mpr
        intro i hi
        have hil : i < prior.size := by rw [hsize]; exact hbefore i hi
        rw [Array.getElem?_eq_getElem hil, Option.getD_some, hprior]
      · apply ih (start + 1) (prior.push (step start).word)
        · simp only [Array.size_push, hsize]
        · intro i hi
          by_cases hil : i < prior.size
          · rw [Array.getElem_push_lt hil, hprior]
          · have he : i = prior.size := by simp only [Array.size_push] at hi; omega
            subst i
            simpa only [hsize] using (Array.getElem_push_eq (xs := prior) (x := (step start).word))
        · intro i hi
          exact hcheck i (by omega)

/-- The indexed row check implies the check used by the existing certificate consumer. -/
theorem checkRows_of_indexed {equation : ℕ → ℕ} {step : ℕ → Step n} {count : ℕ}
    (h : checkRowsIndexed equation step count = true) :
    checkRows equation #[] ((List.range count).map step) = true := by
  simpa only [List.range_eq_range'] using
    checkRows_of_indexed_suffix equation step count 0 #[] rfl
      (by simp) (by simpa only [Nat.zero_add] using fun i hi =>
        List.all_eq_true.mp h i (List.mem_range.mpr hi))

/-- Retain the existing column and basis checks with the indexed row check. -/
def checkIndexed (basis : List (Fin n × ℕ)) (step : ℕ → Step n) (equation : ℕ → ℕ)
    (count : ℕ) : Bool :=
  let data : Data n := ⟨basis, #[]⟩
  let steps := (List.range count).map step
  checkRowsIndexed equation step count && checkColumns data steps && checkBasis data steps

/-- The indexed certificate gives the same free-assignment completeness theorem. -/
theorem complete_of_indexed (basis : List (Fin n × ℕ)) (step : ℕ → Step n) (equation : ℕ → ℕ)
    (count : ℕ) (hc : checkIndexed basis step equation count = true)
    (x : Fin n → ZMod 2) (hx : ∀ i, rowValue x (equation i) = 0) :
    ∃ k : Fin (2 ^ basis.length), ∀ j, x j = bit ((Data.mk basis #[]).code k.val) j := by
  apply complete basis ((List.range count).map step) equation _ x hx
  simp only [checkIndexed, Bool.and_eq_true] at hc
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨checkRows_of_indexed hc.1.1, hc.1.2⟩, hc.2⟩

end Erdos1160.BinaryEchelon

/-- info: 'Erdos1160.BinaryEchelon.rowValue_zero_of_checkRowsIndexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryEchelon.rowValue_zero_of_checkRowsIndexed

/-- info: 'Erdos1160.BinaryEchelon.complete_of_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryEchelon.complete_of_indexed
