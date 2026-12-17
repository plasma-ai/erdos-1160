module

public import Erdos1160.MomentSearch

/-! # Removing the zero coefficients of a character row -/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

variable {keep : ℕ → Bool} {α : Type} {n u p t : ℕ} {l : MomentList} {A : Finset ℕ}

theorem degreeSearch_of_sums (v : α → ℤ) (d : α → ℕ) (f : α → ℤ)
    (hu : u ∈ n.divisors) (hpu : p ∣ u) (hu₂ : 2 ∣ n / u)
    (hkeep : keep u = true) {j : ℕ} (hj : j ∈ ({0, p} : Finset ℕ))
    (htj : ClassConstraint n p t u j)
    (S : Finset α) (hd : ∀ z ∈ S, d z ∈ A)
    (hr : ∀ z ∈ S, (p : ℤ) ∣ (d z : ℤ) - v z)
    (htr : ∀ z ∈ S, TraceAtInvolution 1 u (d z) (f z))
    (hm : ∑ z ∈ S, v z ^ 2 ≤ (t : ℤ))
    (hB : ∑ z ∈ S, f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1)
    (h : ∀ B : ℤ, ((n / u : ℕ) : ℤ) - 1 - ∑ z ∈ S, f z ^ 2 ≤ B →
      traceSearch n u l B (-1 - ∑ z ∈ S, f z * v z)
        (((j * (n / u) ^ 2 : ℕ) : ℤ) - n - ∑ z ∈ S, momentWeight n (d z) (f z) * v z) = true) :
    degreeSearch n p t keep (degreePairs A p t) t 0 (∑ z ∈ S, v z ^ 2)
      (∑ z ∈ S, (d z : ℤ) * v z) l = true := by
  classical
  let T := S.filter fun z => v z ≠ 0
  have hs (g : α → ℤ) (hg : ∀ z, v z = 0 → g z = 0) : ∑ z ∈ T, g z = ∑ z ∈ S, g z :=
    sum_subset (filter_subset _ _) fun z hz h => hg z (by simpa [T, hz] using h)
  have ht : ∑ z ∈ T, f z ^ 2 ≤ ∑ z ∈ S, f z ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => sq_nonneg (f z))
  rw [← hs (fun z => v z ^ 2) (by intro z hz; simp [hz]),
    ← hs (fun z => (d z : ℤ) * v z) (by intro z hz; simp [hz])]
  refine degreeSearch_of_support v d f hu hpu hu₂ hkeep hj htj T ?_
    (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => htr z (mem_filter.mp hz).1) t 0 (fun z _ => Nat.zero_le _) ?_ (ht.trans hB) ?_
  · intro z hz
    obtain ⟨hz', hv⟩ := mem_filter.mp hz
    have hb := (single_le_sum (fun i _ => sq_nonneg (v i)) hz').trans hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_coefficientRange hb, hd z hz'⟩, hv, hr z hz'⟩
  · rwa [hs (fun z => v z ^ 2) (by intro z hz; simp [hz])]
  · rw [hs (fun z => f z * v z) (by intro z hz; simp [hz]),
      hs (fun z => momentWeight n (d z) (f z) * v z) (by intro z hz; simp [hz])]
    exact h _ (by omega)

end Erdos1160.CharacterRows
