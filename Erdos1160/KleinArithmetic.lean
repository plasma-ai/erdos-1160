module

public import Erdos1160.InvolutionDegreeRestriction
public import Erdos1160.KleinMoments
public import Erdos1160.KleinThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arithmetic restrictions on signed degrees and traces -/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

def Entry (m k : ℕ) (r w : ℤ) : Prop :=
  3 ≤ r.natAbs ∧ r.natAbs ^ 2 ≤ 4 * m ∧ r.natAbs ∣ m ∧
    -((r.natAbs : ℕ) : ℤ) < w ∧ w < r.natAbs ∧ 4 ∣ r - w ∧
    (r.natAbs : ℤ) ∣ (↑(m / k) : ℤ) * w ∧ w ^ 2 ≤ 4 * (k : ℤ)

def weight (m : ℕ) (r w : ℤ) : ℤ :=
  r.sign * ((4 * m / r.natAbs : ℕ) : ℤ) * w ^ 2

variable {m k d : ℕ} {b f : ℤ}

theorem entry_of_degree (hb : b ^ 2 = 1) (hd : 3 ≤ d) (hd' : d ^ 2 ≤ 4 * m)
    (hm : (d : ℤ) ∣ (m : ℤ) * b) (ht : TraceAtInvolution 1 (m / k) d f)
    (hs : f ^ 2 ≤ 4 * (k : ℤ)) :
    Entry m k (b * d) (b * f) ∧ (b * (d : ℤ)).natAbs = d ∧
    weight m (b * d) (b * f) = momentWeight (4 * m) d f * b := by
  obtain ⟨hlo, hhi, hmod, _, hdiv⟩ := ht
  have hdv : d ∣ m := by
    apply Int.natCast_dvd_natCast.mp
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · simpa using hm
    · simpa using hm
  have hsg : (d : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rcases sq_eq_one_iff.mp hb with rfl | rfl
  · simp only [one_mul, Entry, Int.natAbs_natCast, weight, hsg, momentWeight, mul_one]
    exact ⟨⟨hd, hd', hdv, hlo, hhi, hmod, hdiv, hs⟩, trivial, trivial⟩
  · simp only [neg_one_mul, Entry, Int.natAbs_neg, Int.natAbs_natCast, weight, Int.sign_neg,
      hsg, momentWeight, neg_sq]
    refine ⟨⟨hd, hd', hdv, by omega, by omega, by omega, ?_, hs⟩, trivial, by ring⟩
    rw [mul_neg]
    exact dvd_neg.mpr hdiv

theorem Entry.trace_odd {r w : ℤ} (e : Entry m k r w) (hm : ¬ 2 ∣ m) :
    2 ∣ w - 1 := by
  have ho : ¬ 2 ∣ r.natAbs := fun h => hm (h.trans e.2.2.1)
  have := e.2.2.2.2.2.1
  omega

theorem three_support {α : Type} [Fintype α] (b : α → ℤ) (e : α)
    (he : b e = 1) (hs : ∑ x, b x ^ 2 = 4) :
    ∃ T : Finset α, T.card = 3 ∧ (∀ x, x ∈ T ↔ x ≠ e ∧ b x ≠ 0) ∧
      (∀ x ∈ T, b x ^ 2 = 1) ∧
      ∀ u : α → ℤ, ∑ x, u x * b x = u e + ∑ x ∈ T, u x * b x := by
  classical
  let T := (univ.erase e).filter (fun x => b x ≠ 0)
  have hm (x : α) : x ∈ T ↔ x ≠ e ∧ b x ≠ 0 := by simp [T]
  have hu (u : α → ℤ) : ∑ x, u x * b x = u e + ∑ x ∈ T, u x * b x := by
    rw [← add_sum_erase _ _ (mem_univ e), he, mul_one]
    congr 1
    exact (sum_subset (filter_subset _ _) (fun x hx hn => by
      have : b x = 0 := by by_contra h; exact hn (mem_filter.mpr ⟨hx, h⟩)
      rw [this, mul_zero])).symm
  have hn : ∑ x ∈ T, b x ^ 2 = 3 := by
    simp only [sq] at hs ⊢
    rw [hu b, he] at hs
    omega
  have hv (x : α) (hx : x ∈ T) : b x ^ 2 = 1 := by
    have hlo := (hm x).mp hx
    have hle := (single_le_sum (fun y _ => sq_nonneg (b y)) hx).trans_eq hn
    have ht : b x = 1 ∨ b x = -1 := by
      by_contra! h
      have : b x ≤ -2 ∨ 2 ≤ b x := by omega
      rcases this with h | h <;> nlinarith
    exact sq_eq_one_iff.mpr ht
  refine ⟨T, ?_, hm, hv, hu⟩
  rw [sum_congr rfl hv, sum_const, nsmul_eq_mul, mul_one] at hn
  exact_mod_cast hn

end Erdos1160.Klein
