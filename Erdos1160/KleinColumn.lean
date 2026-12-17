module

public import Erdos1160.KleinSection
import all Erdos1160.ConjugatorColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The averaged column at an involution

The trace on the fixed space of the odd complement K is an integer.
The resulting linear combination of characters takes value four on
the conjugates of tK and zero elsewhere.
-/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows Erdos1160.PairedPrime

namespace Erdos1160.Klein

variable {G : Type} [Group G] {P : Sylow 2 G} {t : G} {K : Subgroup G} {h : ℕ}

theorem Section.comm (S : Section P t K h) (k : K) : Commute t k.val :=
  (mem_centralizer_singleton_iff.mp ((S.complement k.val).mp k.property).1).symm

variable [Fintype G] [Fintype K]

local instance kleinColumnPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem Section.average (S : Section P t K h) (χ : Irr G) :
    ∃ b : ℤ, (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) = (b : ℂ) := by
  classical
  obtain ⟨m, hm⟩ := exists_average_expansion K t S.order S.comm χ
  have hu : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have he := sum_phase (1 : ZMod 2)
  rw [hu, sum_pair zero_ne_one, phase_zero_right, ite_eq_right one_ne_zero] at he
  have hneg : phase (1 : ZMod 2) 1 = -1 := by linear_combination he
  refine ⟨(m 0 : ℤ) - m 1, ?_⟩
  simpa only [averageColumn, ZMod.val_one, pow_one, hu, sum_pair zero_ne_one, phase_zero_left,
    hneg, mul_one, mul_neg_one, Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_neg,
    sub_eq_add_neg] using hm 1

omit [Fintype K] in
theorem Section.normalizes (S : Section P t K h) (g : G) (hg : g ∈ normalizer (zpowers t : Set G))
    (k : G) (hk : k ∈ K) : g * k * g⁻¹ ∈ K := by
  have htg : MulAut.conj g t = t := by
    have hm : MulAut.conj g t ∈ zpowers t :=
      (mem_normalizer_iff.mp hg t).mp (mem_zpowers t)
    have he : ({1, t} : Set G) = zpowers t := by
      have ht : t ≠ 1 := by
        intro ht
        have := S.order
        simp [ht] at this
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · exact Set.insert_subset (one_mem _) (Set.singleton_subset_iff.mpr (mem_zpowers t))
      · rw [Set.ncard_pair ht.symm, ← Nat.card_coe_set_eq]
        exact ((Nat.card_zpowers t).trans S.order).le
    change MulAut.conj g t ∈ (zpowers t : Set G) at hm
    rw [← he] at hm
    rcases hm with h₁ | h₂
    · have ho := (MulAut.conj g).orderOf_eq t
      rw [h₁, orderOf_one, S.order] at ho
      contradiction
    · exact h₂
  obtain ⟨hc, ho⟩ := (S.complement k).mp hk
  change MulAut.conj g k ∈ K
  rw [S.complement, (MulAut.conj g).orderOf_eq, mem_centralizer_singleton_iff]
  have he := congrArg (MulAut.conj g) (mem_centralizer_singleton_iff.mp hc)
  rw [map_mul, map_mul, htg] at he
  exact ⟨he, ho⟩

open scoped Classical in
theorem Section.indicator (S : Section P t K h) (b : Irr G → ℤ)
    (hb : ∀ χ, (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) = (b χ : ℂ))
    (x : G) : ∑ χ, χ x * (b χ : ℂ) = if ∃ k : K, IsConj x (t * k.val) then 4 else 0 := by
  classical
  have he (χ : Irr G) : (b χ : ℂ) =
      (Nat.card K : ℂ)⁻¹ * ∑ k : K, starRingEnd ℂ (χ (t * k.val)) := by
    simpa using congrArg (starRingEnd ℂ) (hb χ).symm
  simp only [he, mul_left_comm _ (Nat.card K : ℂ)⁻¹, ← mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [← mul_sum]
  split
  · next hx =>
    obtain ⟨k, hk⟩ := hx
    have hχ (χ : Irr G) : χ x = χ (t * k.val) := χ.toClassFunction.apply_eq_of_isConj hk
    obtain ⟨u, hu⟩ := extract_power K S.odd t S.order S.comm
    have hcol := coset_columns (zpowers t) K ((Nat.card_zpowers _).trans S.order) S.normalizes
      t (mem_zpowers _) S.order hu (a := 1) (b := 1) one_ne_zero one_ne_zero k
    simp only [ZMod.val_one, pow_one] at hcol
    simp_rw [hχ]
    rw [hcol, Irr.second_orthogonality, ite_eq_left (IsConj.refl t), S.centralizer_card]
    have hk' : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    push_cast
    field_simp
  · next hx =>
    push Not at hx
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro k _
    rw [Irr.second_orthogonality, ite_eq_right (hx k)]

end Erdos1160.Klein
