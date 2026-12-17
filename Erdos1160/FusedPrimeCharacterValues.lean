module

public import Erdos1160.PairedPrimeTraceRestriction

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160

theorem exists_degree_sub_mul_of_prime_power_fusion {G : Type*} [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (χ : Irr G) (x : G) (hx : x ^ p = 1)
    (hf : ∀ a : ZMod p, a ≠ 0 → IsConj x (x ^ a.val)) :
    ∃ m : ℕ, χ x = χ 1 - p * (m : ℂ) := by
  classical
  obtain ⟨m, hm⟩ := exists_trace_restriction (p := p) χ x hx
  let T (a : ZMod p) := χ (x ^ a.val)
  have hT (a : ZMod p) : T a = χ x + (if a = 0 then χ 1 - χ x else 0) := by
    by_cases h : a = 0
    · subst a
      simp [T]
    · simp only [h, ite_false, add_zero]
      exact (χ.toClassFunction.apply_eq_of_isConj (hf a h)).symm
  have h := invert_expansion T m hm 1
  simp_rw [hT, mul_add, mul_ite, mul_zero] at h
  simp [sum_add_distrib, ← sum_mul, sum_phase] at h
  exact ⟨m 1, by linear_combination -h⟩

end Erdos1160
