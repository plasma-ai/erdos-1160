module

public import Erdos1160.KleinProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The traces for three distinct degrees

A character of unique signed degree on the section is real. For three
distinct signed degrees all the off-diagonal inner products of the signed
characters minus one are nonnegative. Their sum with the squared norms
is zero, so each signed character is one on the section.
-/

@[expose] public section

open Finset

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] {P : Sylow 2 G} {t : G}
variable {K : Subgroup G} [Fintype K] {h m : ℕ}

noncomputable def signedDegree (b : Irr G → ℤ) (χ : Irr G) : ℤ := b χ * χ.degreeNat

theorem Section.distinct (S : Section P t K h) (hm : Nat.card G = 4 * m) (hodd : ¬ 2 ∣ m)
    (b f : Irr G → ℤ) (hb : ∀ χ, (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) = (b χ : ℂ))
    (hf : ∀ χ, χ t = (f χ : ℂ)) (he : b Irr.one = 1) (hc₁ : column b 1 = 0)
    (T : Finset (Irr G)) (ht : T.card = 3) (hT : ∀ χ, χ ∈ T ↔ χ ≠ Irr.one ∧ b χ ≠ 0)
    (hs : ∀ χ ∈ T, b χ ^ 2 = 1) (hd : ∀ χ ∈ T, 3 ≤ χ.degreeNat)
    (hi : ∀ χ ∈ T, (2 : ℤ) ∣ b χ * f χ - 1)
    (hu : Set.InjOn (signedDegree b) T) : ∀ χ ∈ T, b χ * f χ = 1 := by
  classical
  have hc (x : G) : column b x = 4 ∨ column b x = 0 := by
    rw [column, S.indicator b hb]
    split <;> simp
  have hB (x : G) : realColumn b x = 4 ∨ realColumn b x = 0 := by
    rcases hc x with h | h <;> simp [realColumn, h]
  have hBt : realColumn b t = 4 := by
    rw [realColumn, column, S.indicator b hb, ite_eq_left (show ∃ k : K, IsConj t (t * k.val)
      from ⟨1, by rw [Subgroup.coe_one, mul_one]⟩)]
    norm_num
  have hr (χ : Irr G) (hχ : χ ∈ T) : ∀ x, starRingEnd ℂ (χ x) = χ x := by
    apply real_of_unique hb
    intro ψ hb' hd'
    have hψ : ψ ∈ T := by
      rw [hT, hb']
      refine ⟨?_, ((hT χ).mp hχ).2⟩
      rintro rfl
      have h₁ : (Irr.one : Irr G).degreeNat = 1 := by
        exact_mod_cast (Irr.one : Irr G).degreeNat_spec.symm.trans (Irr.one_apply 1)
      have := hd χ hχ
      omega
    exact hu hψ hχ (by simp only [signedDegree, hb', hd'])
  have htr (χ : Irr G) : signedTrace b χ t = ((b χ * f χ : ℤ) : ℝ) := by
    simp [signedTrace, hf]
  intro χ hχ
  have hpar (x : G) (hx : x⁻¹ = x) (hne : realColumn b x ≠ 0) :
      ∃ i : ℤ, signedTrace b χ x - 1 = 2 * (i : ℝ) := by
    have ho : orderOf x = 2 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply orderOf_eq_prime
      · rw [pow_two, ← inv_eq_iff_mul_eq_one]
        exact hx
      · rintro rfl
        simp [realColumn, hc₁] at hne
    have heq : χ x = χ t := χ.toClassFunction.apply_eq_of_isConj (S.fusion _ _ ho S.order)
    have hx' : signedTrace b χ x = signedTrace b χ t := by simp only [signedTrace, heq]
    obtain ⟨i, hi⟩ := hi χ hχ
    rw [hx', htr]
    exact ⟨i, by exact_mod_cast hi⟩
  have hnn (ψ : Irr G) (hψ : ψ ∈ T) (hne : ψ ≠ χ) :
      0 ≤ restrictedProduct (realColumn b) (signedTrace b χ) (signedTrace b ψ) := by
    refine signed_nonneg hc hc₁ he hodd hm (hr χ hχ) (hr ψ hψ) (hs χ hχ) (hs ψ hψ) ?_ hpar
    rw [signedTrace_one, signedTrace_one]
    intro h
    exact hne (hu hψ hχ (by unfold signedDegree; exact_mod_cast h.symm))
  obtain ⟨ψ, η, hψη, hp⟩ := card_eq_two.mp
    (show (T.erase χ).card = 2 by rw [card_erase_of_mem hχ, ht])
  obtain ⟨hpχ, hpT⟩ := mem_erase.mp (hp.symm ▸ mem_insert_self ψ {η} : ψ ∈ T.erase χ)
  obtain ⟨heχ, heT⟩ := mem_erase.mp
    (hp.symm ▸ mem_insert_of_mem (mem_singleton_self η) : η ∈ T.erase χ)
  have heq : signedTrace b χ t = 1 := by
    refine restricted_eq_one hB ?_ (hnn ψ hpT hpχ) (hnn η heT heχ) hBt
    intro x hx
    have hsum : (∑ z ∈ T, signedTrace b z x) = realColumn b x - 1 := by
      have hn : Irr.one ∉ T := by simp [hT]
      have hsum' : (∑ z ∈ insert Irr.one T, signedTrace b z x) = realColumn b x := by
        have h' : (∑ z, signedTrace b z x) = realColumn b x := by
          simp [realColumn, column, Complex.re_sum, signedTrace, mul_comm]
        rw [← h']
        apply sum_subset (subset_univ _)
        intro z _ hz
        have hz' : b z = 0 := by
          by_contra hn'
          exact hz (mem_insert.mpr (or_iff_not_imp_left.mpr fun h => (hT z).mpr ⟨h, hn'⟩))
        simp [signedTrace, hz']
      rw [sum_insert hn, show signedTrace b Irr.one x = 1 by simp [signedTrace, he]] at hsum'
      linarith
    rw [← insert_erase hχ, sum_insert (notMem_erase _ _), hp, sum_pair hψη, hx] at hsum
    linarith
  rw [htr] at heq
  exact_mod_cast heq

end Erdos1160.Klein
