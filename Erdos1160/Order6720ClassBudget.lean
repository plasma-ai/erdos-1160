module

public import Erdos1160.ConjugacyActionIncidence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos1160.Order6720

theorem two_classes_of_incidence_budget {α : Type*} (s : Finset α) (k m : α → ℕ)
    (hk : ∑ x ∈ s, k x = 3) (hm : ∑ x ∈ s, m x ≤ 256)
    (hrow : ∀ x ∈ s, (k x = 1 ∧ m x = 120) ∨ (k x = 2 ∧ (m x = 30 ∨ m x = 240))) :
    ∃ a ∈ s, ∃ b ∈ s, m a = 120 ∧ m b = 30 ∧ ∀ x ∈ s, x = a ∨ x = b := by
  classical
  have ha : ∃ a ∈ s, m a = 120 := by
    by_contra! hn
    have he : ∑ x ∈ s, k x = ∑ _x ∈ s, 2 := sum_congr rfl fun x hx => by
      rcases hrow x hx with h | h
      · exact (hn x hx h.2).elim
      · exact h.1
    simp only [sum_const, Nat.nsmul_eq_mul] at he
    omega
  have hb : ∃ b ∈ s, m b = 30 := by
    by_contra! hn
    have he : ∑ x ∈ s, m x = ∑ x ∈ s, 120 * k x := sum_congr rfl fun x hx => by
      have hr := hrow x hx
      have hh := hn x hx
      omega
    rw [← mul_sum, hk] at he
    omega
  obtain ⟨a, ha, hma⟩ := ha
  obtain ⟨b, hb, hmb⟩ := hb
  have hab : a ≠ b := by rintro rfl; omega
  refine ⟨a, ha, b, hb, hma, hmb, ?_⟩
  intro x hx
  by_contra! hne
  have hsub : ({x,a,b} : Finset α) ⊆ s := by simpa only [insert_subset_iff, singleton_subset_iff] using ⟨hx, ha, hb⟩
  have hle := sum_le_sum_of_subset (f := k) hsub
  rw [sum_insert (by simp [hne.1, hne.2]), sum_pair hab, hk] at hle
  have hra := hrow a ha
  have hrb := hrow b hb
  have hrx := hrow x hx
  omega

end Erdos1160.Order6720
