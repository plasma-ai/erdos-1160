module

public import Erdos1160.DegreeSupport
public import Erdos1160.MomentRows

/-!
# Searching character degrees before evaluating involution traces

Each list entry gives a degree, a total signed coefficient and a multiplicity.
The multiplicity is one except for the exceptional characters. Their values
at the involution agree, so one choice of trace suffices for the entire set.
-/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.CharacterRows

abbrev MomentList := List (ℕ × ℤ × ℕ)

/-- Allowed steps of four from the character degree at an involution. -/
def traceSteps (u d : ℕ) : Finset ℕ :=
  (range (d / 2 + 1)).filter fun j =>
    0 < j ∧ 2 * j < d ∧ (d : ℤ) ∣ (u : ℤ) * ((d : ℤ) - 4 * j)

/-- The unused part of the column norm, trace sum and class multiplication sum. -/
def traceSearch (n u : ℕ) : MomentList → ℤ → ℤ → ℤ → Bool
  | [], B, L, Z => decide (0 ≤ B ∧ L = 0 ∧ Z = 0)
  | (d, b, k) :: l, B, L, Z =>
    decide (∃ j ∈ traceSteps u d,
      let f := (d : ℤ) - 4 * j
      (k : ℤ) * f ^ 2 ≤ B ∧
      traceSearch n u l (B - k * f ^ 2) (L - f * b) (Z - momentWeight n d f * b) = true)

/-- Search for an involution class satisfying the two moment equations. -/
def classSearch (n p t : ℕ) (keep : ℕ → Bool) (l : MomentList) : Bool :=
  decide (∃ u ∈ socleFactoredDivisors n, p ∣ u ∧ 2 ∣ n / u ∧ keep u = true ∧
    ∃ j ∈ ({0, p} : Finset ℕ), ClassConstraint n p t u j ∧
      traceSearch n u l (((n / u : ℕ) : ℤ) - 1) (-1) (((j * (n / u) ^ 2 : ℕ) : ℤ) - n) = true)

/-- Search the common degrees in increasing order, subject to the degree sum. -/
def degreeSearch (n p t : ℕ) (keep : ℕ → Bool) (A : Finset (ℤ × ℕ)) :
    ℕ → ℕ → ℤ → ℤ → MomentList → Bool
  | 0, _, m, w, l => decide (m = 0 ∧ w = 0 ∧ classSearch n p t keep l = true)
  | fuel + 1, lo, m, w, l =>
    if m = 0 then decide (w = 0 ∧ classSearch n p t keep l = true)
    else decide (∃ z ∈ A, lo ≤ z.2 ∧ z.1 ^ 2 ≤ m ∧
      degreeSearch n p t keep A fuel z.2 (m - z.1 ^ 2) (w - z.2 * z.1) ((z.2, z.1, 1) :: l) = true)

variable {keep : ℕ → Bool} {n u p t d k : ℕ} {l : MomentList} {f b B L Z : ℤ}

theorem traceSearch_cons (hf : TraceAtInvolution 1 u d f) (hB : (k : ℤ) * f ^ 2 ≤ B)
    (h : traceSearch n u l (B - k * f ^ 2) (L - f * b) (Z - momentWeight n d f * b) = true) :
    traceSearch n u ((d, b, k) :: l) B L Z = true := by
  obtain ⟨hl, hh, ⟨j, hj⟩, _, hd⟩ := hf
  rw [traceSearch, decide_eq_true_eq]
  have he : (d : ℤ) - 4 * j.toNat = f := by omega
  refine ⟨j.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, ?_⟩, ?_⟩
  · rwa [he]
  · dsimp only
    rw [he]
    exact ⟨hB, h⟩

variable {α : Type} {A : Finset (ℤ × ℕ)}

private theorem finish_search (fuel lo : ℕ)
    (hu : u ∈ n.divisors) (hpu : p ∣ u) (hu₂ : 2 ∣ n / u)
    (hkeep : keep u = true) {j : ℕ} (hj : j ∈ ({0, p} : Finset ℕ))
    (htj : ClassConstraint n p t u j)
    (h : traceSearch n u l (((n / u : ℕ) : ℤ) - 1) (-1)
      (((j * (n / u) ^ 2 : ℕ) : ℤ) - n) = true) :
    degreeSearch n p t keep A fuel lo 0 0 l = true := by
  have hc : classSearch n p t keep l = true := by
    rw [classSearch, decide_eq_true_eq, socleFactoredDivisors_eq]
    exact ⟨u, hu, hpu, hu₂, hkeep, j, hj, htj, h⟩
  cases fuel <;> simp [degreeSearch, hc]

theorem degreeSearch_of_support (v : α → ℤ) (d : α → ℕ) (f : α → ℤ)
    (hu : u ∈ n.divisors) (hpu : p ∣ u) (hu₂ : 2 ∣ n / u)
    (hkeep : keep u = true) {j : ℕ} (hj : j ∈ ({0, p} : Finset ℕ))
    (htj : ClassConstraint n p t u j)
    (S : Finset α) (hA : ∀ z ∈ S, (v z, d z) ∈ A) (hv : ∀ z ∈ S, v z ≠ 0)
    (htr : ∀ z ∈ S, TraceAtInvolution 1 u (d z) (f z))
    (fuel lo : ℕ) (hl : ∀ z ∈ S, lo ≤ d z) (hf : ∑ z ∈ S, v z ^ 2 ≤ (fuel : ℤ))
    (hB : ∑ z ∈ S, f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1)
    (h : traceSearch n u l (((n / u : ℕ) : ℤ) - 1 - ∑ z ∈ S, f z ^ 2)
      (-1 - ∑ z ∈ S, f z * v z)
      (((j * (n / u) ^ 2 : ℕ) : ℤ) - n - ∑ z ∈ S, momentWeight n (d z) (f z) * v z) = true) :
    degreeSearch n p t keep A fuel lo (∑ z ∈ S, v z ^ 2) (∑ z ∈ S, (d z : ℤ) * v z) l = true := by
  classical
  induction fuel generalizing S lo l with
  | zero =>
    have hempty : S = ∅ := by
      by_contra! h
      obtain ⟨z, hz⟩ := h
      have hh := single_le_sum (fun i _ => sq_nonneg (v i)) hz
      have := sq_pos_of_ne_zero (hv _ hz)
      omega
    subst S
    simp only [sum_empty, sub_zero] at h ⊢
    exact finish_search _ _ hu hpu hu₂ hkeep hj htj h
  | succ fuel ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp only [sum_empty, sub_zero] at h ⊢
      exact finish_search _ _ hu hpu hu₂ hkeep hj htj h
    obtain ⟨z, hz, hmin⟩ := exists_min_image S d hs
    have hsq := single_le_sum (fun i _ => sq_nonneg (v i)) hz
    have hp := sq_pos_of_ne_zero (hv z hz)
    rw [degreeSearch, ite_eq_right (by omega : ∑ z ∈ S, v z ^ 2 ≠ 0), decide_eq_true_eq]
    refine ⟨(v z, d z), hA z hz, hl z hz, hsq, ?_⟩
    dsimp only
    rw [← sum_erase_eq_sub hz, ← sum_erase_eq_sub hz]
    refine ih (S.erase z) (fun i hi => hA i (mem_of_mem_erase hi))
      (fun i hi => hv i (mem_of_mem_erase hi)) (fun i hi => htr i (mem_of_mem_erase hi))
      (d z) (fun i hi => hmin i (mem_of_mem_erase hi)) ?_ ?_ ?_
    · rw [sum_erase_eq_sub hz]
      omega
    · rw [sum_erase_eq_sub hz]
      linarith [sq_nonneg (f z)]
    · apply traceSearch_cons (htr z hz)
      · rw [sum_erase_eq_sub hz]
        simpa only [Nat.cast_one, one_mul] using (by omega :
          f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1 - (∑ i ∈ S, f i ^ 2 - f z ^ 2))
      · have hsub (x y z : ℤ) : x - (y - z) - z = x - y := by omega
        simp only [sum_erase_eq_sub hz, Nat.cast_one, one_mul, hsub]
        exact h

end Erdos1160.CharacterRows
