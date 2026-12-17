module

public import Erdos1160.WeightedFusion

/-! # A single row for the full group of multipliers -/

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {α : Type*} [Fintype α]

local notation "R" => ZMod p

theorem full_projection [Nonempty α] (U : Finset R) (hU : (0 : R) ∉ U)
    (hone : (1 : R) ∈ U)
    (T : α → R → ℂ) (m : α → R → ℕ) (d : α → ℕ) (hd : ∀ x, 0 < d x)
    (hexp : ∀ x a, T x a = ∑ j, (m x j : ℂ) * phase j a)
    (hcol : ∀ a b, a ≠ 0 → b ≠ 0 → ∑ x, T x a * starRingEnd ℂ (T x b) =
      ∑ v ∈ U, if a = v * b then (p : ℂ) else 0)
    (hid : ∀ a, a ≠ 0 → ∑ x, (d x : ℂ) * T x a = 0)
    (e : α) (he : ∀ a, T e a = 1) (hc : U.card = p - 1) :
    ∃ v : α → ℤ, v e = 1 ∧ (∑ z, v z ^ 2) = p ∧
      (∀ z, (p : ℤ) ∣ ((∑ j, m z j : ℕ) : ℤ) - v z) ∧
      ∀ (F : α → ℤ) (w : ℤ), (∀ a : R, a ≠ 0 → ∑ i, (F i : ℂ) * T i a = (w : ℂ)) →
        (∑ i, F i * v i) = w := by
  classical
  obtain ⟨v, s, h, D, E, hs, hve, hne, hk, hE, hn, _, hr, hw⟩ :=
    weighted_fusion U hU hone T m d hd hexp hcol hid e he
  have hp : p.Prime := Fact.out
  have ht : 0 < U.card := card_pos.mpr ⟨1, hone⟩
  have hcard : E.card = 1 := Nat.eq_of_mul_eq_mul_right ht (by rw [one_mul, hk, hc])
  obtain ⟨x, rfl⟩ := card_eq_one.mp hcard
  have hx : x ≠ e := fun h => hne (h ▸ mem_singleton_self x)
  obtain ⟨_, hh⟩ := hE x (mem_singleton_self _)
  let w (z : α) := v z + if x = z then s else 0
  have hp' : (p : ℤ) = U.card + (1 : ℤ) := by omega
  refine ⟨w, by simp [w, hx, hve], ?_, ?_, ?_⟩
  · have hsq (z : α) : w z ^ 2 = v z ^ 2 + if x = z then 2 * s * v z + 1 else 0 := by
      unfold w
      split
      · rcases hs with rfl | rfl <;> ring
      · ring
    simp only [hsq, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, hh]
    linarith
  · intro z
    have hv := hr z
    by_cases hz : z = x
    · subst z
      simp only [mem_singleton, ite_true] at hv
      simp only [w, ite_true]
      obtain ⟨a, ha⟩ := hv
      refine ⟨a - s, ?_⟩
      linear_combination ha + s * hp'
    · simpa only [mem_singleton, ite_eq_right hz, w, ite_eq_right (Ne.symm hz),
        sub_zero, add_zero] using hv
  · intro F a hF
    simpa only [w, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ,
      ite_true] using hw x (mem_singleton_self _) F a hF

end Erdos1160.CharacterRows
