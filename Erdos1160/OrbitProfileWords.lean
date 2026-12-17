module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting ordered lists of transitive orbit types -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orbit labels in these lists have total weight `n`, with at most `k` labels. -/
def orbitProfileWords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) : ℕ → ℕ → Finset (List ι)
  | 0, n => if n = 0 then {[]} else ∅
  | k + 1, n => if n = 0 then {[]} else univ.biUnion fun i =>
      if w i ≤ n then (orbitProfileWords w k (n - w i)).image (List.cons i) else ∅

theorem mem_orbitProfileWords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (l : List ι) {k : ℕ} (hk : l.length ≤ k) :
    l ∈ orbitProfileWords w k (l.map w).sum := by
  induction k generalizing l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, orbitProfileWords]
  | succ k ih =>
    cases l with
    | nil => simp [orbitProfileWords]
    | cons i l =>
      have hpos : 0 < w i + (l.map w).sum := Nat.add_pos_left (hw i) _
      simp only [List.map_cons, List.sum_cons, orbitProfileWords, Nat.ne_of_gt hpos, ↓reduceIte]
      refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact mem_image.mpr ⟨l, ih l (by simpa using hk), rfl⟩

theorem orbitProfileWords_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) {k n : ℕ} {l : List ι} (hl : l ∈ orbitProfileWords w k n) :
    (l.map w).sum = n := by
  induction k generalizing n l with
  | zero =>
    by_cases he : n = 0
    · simp [orbitProfileWords,he] at hl
      simp [hl,he]
    · simp [orbitProfileWords,he] at hl
  | succ k ih =>
    by_cases he : n = 0
    · simp [orbitProfileWords,he] at hl
      simp [hl,he]
    · rw [orbitProfileWords,ite_eq_right he] at hl
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
      split at hi
      · obtain ⟨l',hm,rfl⟩ := mem_image.mp hi
        simp only [List.map_cons,List.sum_cons,ih hm]
        omega
      · simp at hi

/-- An upper bound for each choice of first orbit bounds all profiles. -/
theorem card_orbitProfileWords_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (B : ℕ → ℕ) {N : ℕ} (hB0 : 1 ≤ B 0)
    (hstep : ∀ n ≤ N, 0 < n → (∑ i, if w i ≤ n then B (n - w i) else 0) ≤ B n)
    (k n : ℕ) (hn : n ≤ N) : (orbitProfileWords w k n).card ≤ B n := by
  induction k generalizing n with
  | zero =>
    by_cases he : n = 0
    · simpa [orbitProfileWords, he] using hB0
    · simp [orbitProfileWords, he]
  | succ k ih =>
    by_cases he : n = 0
    · simpa [orbitProfileWords, he] using hB0
    · rw [orbitProfileWords, ite_eq_right he]
      apply card_biUnion_le.trans
      apply le_trans _ (hstep n hn (Nat.pos_of_ne_zero he))
      apply sum_le_sum
      intro i _
      by_cases hw : w i ≤ n
      · simp only [hw, ↓reduceIte]
        exact card_image_le.trans (ih _ ((Nat.sub_le _ _).trans hn))
      · simp [hw]

end Erdos1160
