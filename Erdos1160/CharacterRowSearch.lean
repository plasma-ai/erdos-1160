module

public import Erdos1160.PrimeCharacterCensus
public import Erdos1160.SeedThirteenPrimeSocleDivisors

/-!
# An integer search for the common character entries

Choose the next nonzero coefficient in order of nondecreasing degree.
Each choice consumes its square from the available norm. Repeated pairs
are allowed, since distinct irreducible characters may have equal degrees.
-/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.CharacterRows

/-- Possible nonprincipal character degrees. -/
def degreeTable (n : ℕ) : Finset ℕ :=
  (socleFactoredDivisors n).filter fun d => 3 ≤ d ∧ d ^ 2 ≤ n

theorem mem_degreeTable {n d : ℕ} (hn : n ≠ 0)
    (hd : 3 ≤ d ∧ d ^ 2 ≤ n ∧ d ∣ n) : d ∈ degreeTable n := by
  rw [degreeTable, socleFactoredDivisors_eq]
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.2.2, hn⟩, hd.1, hd.2.1⟩

/-- The coefficient interval for norm at most `t`. -/
def coefficientRange (t : ℕ) : Finset ℤ := Icc (-(t.sqrt : ℤ)) (t.sqrt : ℤ)

theorem mem_coefficientRange {t : ℕ} {b : ℤ} (h : b ^ 2 ≤ (t : ℤ)) :
    b ∈ coefficientRange t := by
  have h' : b.natAbs ≤ t.sqrt := Nat.le_sqrt'.mpr (by
    exact_mod_cast (show (b.natAbs : ℤ) ^ 2 ≤ (t : ℤ) by
      rw [Int.natCast_natAbs, sq_abs]; exact h))
  rw [coefficientRange, mem_Icc]
  omega

/-- Admissible pairs of common coefficient and character degree. -/
def commonPairs (n p t c bad : ℕ) : Finset (ℤ × ℕ) :=
  (coefficientRange t ×ˢ degreeTable n).filter fun z =>
    z.1 ≠ 0 ∧ DegreeResidue p c bad z.2 z.1

/-- Search the common entries with the remaining norm and weighted degree sum. -/
def rowSearch (A : Finset (ℤ × ℕ)) : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, m, w => decide (m = 0 ∧ w = 0)
  | fuel + 1, lo, m, w =>
    if m = 0 then decide (w = 0)
    else decide (∃ z ∈ A, lo ≤ z.2 ∧ z.1 ^ 2 ≤ m ∧
      rowSearch A fuel z.2 (m - z.1 ^ 2) (w - z.2 * z.1) = true)

variable {α : Type*}

private theorem rowSearch_of_support (A : Finset (ℤ × ℕ)) (v : α → ℤ) (d : α → ℕ)
    (S : Finset α) (hA : ∀ z ∈ S, (v z, d z) ∈ A) (hv : ∀ z ∈ S, v z ≠ 0)
    (fuel lo : ℕ) (hl : ∀ z ∈ S, lo ≤ d z) (hf : ∑ z ∈ S, v z ^ 2 ≤ (fuel : ℤ)) :
    rowSearch A fuel lo (∑ z ∈ S, v z ^ 2) (∑ z ∈ S, (d z : ℤ) * v z) = true := by
  classical
  induction fuel generalizing S lo with
  | zero =>
    have hempty : S = ∅ := by
      by_contra! h
      obtain ⟨z, hz⟩ := h
      have hh := single_le_sum (fun i _ => sq_nonneg (v i)) hz
      have := sq_pos_of_ne_zero (hv _ hz)
      omega
    simp [rowSearch, hempty]
  | succ fuel ih =>
    by_cases he : S = ∅
    · simp [rowSearch, he]
    obtain ⟨z, hz, hmin⟩ := exists_min_image S d (nonempty_iff_ne_empty.mpr he)
    have hs := single_le_sum (fun i _ => sq_nonneg (v i)) hz
    have hp := sq_pos_of_ne_zero (hv _ hz)
    rw [rowSearch, ite_eq_right (by omega : (∑ z ∈ S, v z ^ 2) ≠ 0), decide_eq_true_eq]
    refine ⟨(v z, d z), hA z hz, hl z hz, hs, ?_⟩
    dsimp only
    rw [← sum_erase_eq_sub hz, ← sum_erase_eq_sub hz]
    refine ih (S.erase z) (fun i hi => hA i (mem_of_mem_erase hi))
      (fun i hi => hv i (mem_of_mem_erase hi)) (d z)
      (fun i hi => hmin i (mem_of_mem_erase hi)) ?_
    rw [sum_erase_eq_sub hz]
    omega

/-- The finite search covers all common entries on the specified support. -/
theorem rowSearch_of_sums {n p t c bad : ℕ} (v : α → ℤ) (d : α → ℕ)
    (S : Finset α) (hd : ∀ z ∈ S, d z ∈ degreeTable n)
    (hr : ∀ z ∈ S, DegreeResidue p c bad (d z) (v z))
    (hm : ∑ z ∈ S, v z ^ 2 ≤ (t : ℤ)) :
    rowSearch (commonPairs n p t c bad) t 0 (∑ z ∈ S, v z ^ 2)
      (∑ z ∈ S, (d z : ℤ) * v z) = true := by
  classical
  let T := S.filter fun z => v z ≠ 0
  have hs (f : α → ℤ) (hf : ∀ z, v z = 0 → f z = 0) : ∑ z ∈ T, f z = ∑ z ∈ S, f z :=
    sum_subset (filter_subset _ _) fun z hz h => hf z (by simpa [T, hz] using h)
  rw [← hs (fun z => v z ^ 2) (by intro z hz; simp [hz]),
    ← hs (fun z => (d z : ℤ) * v z) (by intro z hz; simp [hz])]
  refine rowSearch_of_support _ v d T ?_ (fun z hz => (mem_filter.mp hz).2) t 0
    (fun z _ => Nat.zero_le _) ?_
  · intro z hz
    obtain ⟨hz', hv⟩ := mem_filter.mp hz
    have hb := (single_le_sum (fun i _ => sq_nonneg (v i)) hz').trans hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_coefficientRange hb, hd z hz'⟩, hv, hr z hz'⟩
  · rwa [hs (fun z => v z ^ 2) (by intro z hz; simp [hz])]

end Erdos1160.CharacterRows
