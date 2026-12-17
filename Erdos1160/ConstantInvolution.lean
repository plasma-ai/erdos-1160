module

public import Erdos1160.PrimeClassSquareCoefficient
import all Erdos1160.PrimeClassSquareCoefficient

/-! # Factorizations of generators of the same subgroup of prime order -/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

theorem constant_involution_coefficient {G : Type} [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (P : Subgroup G) (t : G) (ht : orderOf t = 2)
    (hP : Nat.card P = p) (hcent : centralizer (P : Set G) = P) :
    ∃ k ∈ ({0, p} : Finset ℕ), ∀ x : G, zpowers x = P →
      MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
        (ConjClasses.mk x) = k := by
  classical
  by_cases h : ∃ a ∈ (ConjClasses.mk t).carrier, ∀ x ∈ P, a * x * a⁻¹ = x⁻¹
  · obtain ⟨a, ha, hi⟩ := h
    refine ⟨p, by simp, fun x hx => ?_⟩
    have hc := ConjClasses.mem_carrier_iff_mk_eq.mp ha
    have ht' : orderOf a = 2 := by
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc).symm
      rw [← hg]
      exact ((MulAut.conj g).orderOf_eq t).trans ht
    rw [← hc]
    refine classMulCoeff_square_eq_prime_of_inverts hp _ _ ?_ ht' (hi x (hx ▸ mem_zpowers x)) ?_
    · rw [← Nat.card_zpowers, hx, hP]
    · rw [hx]
      simpa only [← hx, zpowers_eq_closure, centralizer_closure] using hcent
  refine ⟨0, by simp, fun x hx => ?_⟩
  by_contra hn
  rw [MonoidAlgebra.classMulCoeff_eq (z := x) ConjClasses.mem_carrier_mk] at hn
  obtain ⟨⟨⟨a, b⟩, ha, hb, he⟩⟩ := (Nat.card_ne_zero.mp hn).1
  change a * b = x at he
  have ha' := inverse_of_class_involution t ht ha
  have hb' := inverse_of_class_involution t ht hb
  have haa : a * a = 1 := by simpa only [ha'] using inv_mul_cancel a
  have hi : MulAut.conj a x = x⁻¹ := by
    change a * x * a⁻¹ = x⁻¹
    rw [← he, mul_inv_rev, ha', hb', ← mul_assoc a a, haa, one_mul]
  apply h
  refine ⟨a, ha, ?_⟩
  rw [← hx]
  intro y hy
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
  change MulAut.conj a (x ^ j) = _
  rw [map_zpow, hi, inv_zpow]

end Erdos1160.CharacterRows
