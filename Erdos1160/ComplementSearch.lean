module

public import Erdos1160.ComplementRows
public import Erdos1160.MomentSearch

/-!
# Searching full-fusion rows with a centralizer complement

The square root of the weighted class product sum is a multiple
of the normalizer order. For an even complement we may take the
involution inside it and impose a second congruence.
-/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.CharacterRows

def squareTest (q : ℤ) : Bool := decide (q = (q.toNat.sqrt : ℤ) ^ 2)

theorem squareTest_of_square (w : ℕ) : squareTest ((w : ℤ) ^ 2) = true := by
  rw [squareTest, decide_eq_true_eq, ← Int.natCast_pow, Int.toNat_natCast, Nat.sqrt_eq',
    Int.natCast_pow]

def complementarySteps (p c u d : ℕ) : Finset ℕ :=
  (traceSteps u d).filter fun j =>
    ((if 2 ∣ c then p else 1 : ℕ) : ℤ) ∣ (d : ℤ) - ((d : ℤ) - 4 * j)

def complementaryTraces (n p c u : ℕ) : MomentList → ℤ → ℤ → ℤ → Bool
  | [], B, L, Z =>
    let q := (p : ℤ) * c * Z
    let w := q.toNat.sqrt
    decide (0 ≤ B ∧ L = 0 ∧ squareTest q = true ∧
      p * c * (p - 1) ∣ w ∧ w < p * c * (p - 1) * (n / u))
  | (d, b, k) :: l, B, L, Z =>
    decide (∃ j ∈ complementarySteps p c u d,
      let f := (d : ℤ) - 4 * j
      (k : ℤ) * f ^ 2 ≤ B ∧
      complementaryTraces n p c u l (B - k * f ^ 2) (L - f * b)
        (Z + momentWeight n d f * b) = true)

def complementaryClasses (n p c : ℕ) (l : MomentList) : Bool :=
  decide (∃ u ∈ socleFactoredDivisors n, (2 ∣ c ∨ p ∣ u) ∧
    (2 ∣ n / u ∧ (2 ∣ c → classCompatible p c (n / u))) ∧
    complementaryTraces n p c u l (((n / u : ℕ) : ℤ) - 1) (-1) n = true)

/-- Search the common degrees in increasing order, subject to the degree sum. -/
def complementaryDegrees (n p c : ℕ) (A : Finset (ℤ × ℕ)) :
    ℕ → ℕ → ℤ → ℤ → MomentList → Bool
  | 0, _, m, w, l => decide (m = 0 ∧ w = 0 ∧ complementaryClasses n p c l = true)
  | fuel + 1, lo, m, w, l =>
    if m = 0 then decide (w = 0 ∧ complementaryClasses n p c l = true)
    else decide (∃ z ∈ A, lo ≤ z.2 ∧ z.1 ^ 2 ≤ m ∧
      complementaryDegrees n p c A fuel z.2 (m - z.1 ^ 2) (w - z.2 * z.1)
        ((z.2, z.1, 1) :: l) = true)

variable {n u p c d k : ℕ} {l : MomentList} {f b B L Z : ℤ}

theorem complementaryTraces_cons (hf : TraceAtInvolution (if 2 ∣ c then p else 1) u d f)
    (hB : (k : ℤ) * f ^ 2 ≤ B)
    (h : complementaryTraces n p c u l (B - k * f ^ 2) (L - f * b)
      (Z + momentWeight n d f * b) = true) :
    complementaryTraces n p c u ((d, b, k) :: l) B L Z = true := by
  obtain ⟨hl, hh, ⟨j, hj⟩, hres, hd⟩ := hf
  rw [complementaryTraces, decide_eq_true_eq]
  have he : (d : ℤ) - 4 * j.toNat = f := by omega
  refine ⟨j.toNat, mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega), by omega, by omega, ?_⟩, ?_⟩, ?_⟩
  · rwa [he]
  · rwa [he]
  · dsimp only
    rw [he]
    exact ⟨hB, h⟩

variable {α : Type} {A : Finset (ℤ × ℕ)}

private theorem finish_search (fuel lo : ℕ)
    (hu : u ∈ n.divisors) (hpu : 2 ∣ c ∨ p ∣ u)
    (hu₂ : (2 ∣ n / u ∧ (2 ∣ c → classCompatible p c (n / u))))
    (h : complementaryTraces n p c u l (((n / u : ℕ) : ℤ) - 1) (-1)
      n = true) :
    complementaryDegrees n p c A fuel lo 0 0 l = true := by
  have hc : complementaryClasses n p c l = true := by
    rw [complementaryClasses, decide_eq_true_eq, socleFactoredDivisors_eq]
    exact ⟨u, hu, hpu, hu₂, h⟩
  cases fuel <;> simp [complementaryDegrees, hc]

theorem complementaryDegrees_of_support (v : α → ℤ) (d : α → ℕ) (f : α → ℤ)
    (hu : u ∈ n.divisors) (hpu : 2 ∣ c ∨ p ∣ u)
    (hu₂ : (2 ∣ n / u ∧ (2 ∣ c → classCompatible p c (n / u))))
    (S : Finset α) (hA : ∀ z ∈ S, (v z, d z) ∈ A) (hv : ∀ z ∈ S, v z ≠ 0)
    (htr : ∀ z ∈ S, TraceAtInvolution (if 2 ∣ c then p else 1) u (d z) (f z))
    (fuel lo : ℕ) (hl : ∀ z ∈ S, lo ≤ d z) (hf : ∑ z ∈ S, v z ^ 2 ≤ (fuel : ℤ))
    (hB : ∑ z ∈ S, f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1)
    (h : complementaryTraces n p c u l (((n / u : ℕ) : ℤ) - 1 - ∑ z ∈ S, f z ^ 2)
      (-1 - ∑ z ∈ S, f z * v z)
      ((n : ℤ) + ∑ z ∈ S, momentWeight n (d z) (f z) * v z) = true) :
    complementaryDegrees n p c A fuel lo (∑ z ∈ S, v z ^ 2)
      (∑ z ∈ S, (d z : ℤ) * v z) l = true := by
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
    simp only [sum_empty, sub_zero, add_zero] at h ⊢
    exact finish_search _ _ hu hpu hu₂ h
  | succ fuel ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp only [sum_empty, sub_zero, add_zero] at h ⊢
      exact finish_search _ _ hu hpu hu₂ h
    obtain ⟨z, hz, hmin⟩ := exists_min_image S d hs
    have hsq := single_le_sum (fun i _ => sq_nonneg (v i)) hz
    have hp := sq_pos_of_ne_zero (hv z hz)
    rw [complementaryDegrees, ite_eq_right (by omega : ∑ z ∈ S, v z ^ 2 ≠ 0), decide_eq_true_eq]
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
    · apply complementaryTraces_cons (htr z hz)
      · rw [sum_erase_eq_sub hz]
        simpa only [Nat.cast_one, one_mul] using (by omega :
          f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1 - (∑ i ∈ S, f i ^ 2 - f z ^ 2))
      · have hsub (x y z : ℤ) : x - (y - z) - z = x - y := by omega
        have hadd (x y z : ℤ) : x + (y - z) + z = x + y := by omega
        simp only [sum_erase_eq_sub hz, Nat.cast_one, one_mul, hsub, hadd]
        exact h

end Erdos1160.CharacterRows
