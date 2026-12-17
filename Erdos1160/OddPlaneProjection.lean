module

public import Erdos1160.KleinRank
public import Erdos1160.OddPlaneCharacters
import all Erdos1160.EndomorphismDegrees

/-!
# Restriction to an abelian group of order 25

Subtract each multiplicity from the multiplicity of the trivial
character. Only nonidentity elements contribute to these differences.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows
open scoped IsMulCommutative Classical

namespace Erdos1160.OddPlane

variable {A G : Type} [Group A] [Fintype A] [IsMulCommutative A] [Group G] [Fintype G]

theorem restriction (hA : Nat.card A = 25) (f : A →* G) :
    ∃ m : Irr G → Irr A → ℕ,
      (∀ χ i, 25 * (m χ i : ℂ) = ∑ x : A, χ (f x) * starRingEnd ℂ (i x)) ∧
      (∀ χ, ∑ i, m χ i = χ.degreeNat) := by
  classical
  let F (χ : Irr G) : ClassFunction A := by
    let σ : Representation ℂ A χ.exists_simple'.choose := (Klein.moduleRep χ).comp f
    exact σ.classFunction
  have hf (χ : Irr G) (x : A) : F χ x = χ (f x) := Klein.moduleRep_char χ (f x)
  have hint (χ : Irr G) (i : Irr A) :
      ∃ n : ℕ, ClassFunction.cfInner (F χ) i.toClassFunction = (n : ℂ) := by
    let σ : Representation ℂ A χ.exists_simple'.choose := (Klein.moduleRep χ).comp f
    exact character_multiplicity σ i
  choose m hm using hint
  refine ⟨m, ?_, ?_⟩
  · intro χ i
    have h := hm χ i
    rw [ClassFunction.cfInner_def, Fintype.card_eq_nat_card, hA] at h
    push_cast at h
    rw [inv_mul_eq_iff_eq_mul₀ (by norm_num : (25 : ℂ) ≠ 0)] at h
    simp only [hf, Irr.coe_apply] at h
    exact h.symm
  · intro χ
    have h := congrArg (fun ψ : ClassFunction A => ψ 1)
      (ClassFunction.eq_sum_cfInner_smul (F χ))
    simp only [hf, map_one, Irr.degreeNat_spec, ClassFunction.sum_apply, ClassFunction.smul_apply,
      hm, smul_eq_mul, Irr.coe_apply, value_one hA, mul_one] at h
    exact_mod_cast h.symm

def Fusion (f : A →* G) : Prop :=
  ∀ x y : A, x ≠ 1 →
    (∑ χ : Irr G, χ (f x) * starRingEnd ℂ (χ (f y))) =
      (if x = y then (25 : ℂ) else 0) + (if x = y⁻¹ then (25 : ℂ) else 0)

omit [IsMulCommutative A] in
theorem difference_expansion (f : A →* G)
    (m : Irr G → Irr A → ℕ)
    (hm : ∀ χ i, 25 * (m χ i : ℂ) = ∑ x : A, χ (f x) * starRingEnd ℂ (i x))
    (i : Irr A) (χ : Irr G) :
    25 * (((m χ Irr.one : ℤ) - m χ i : ℤ) : ℂ) =
      ∑ x : A, χ (f x) * (1 - starRingEnd ℂ (i x)) := by
  push_cast
  rw [mul_sub, hm, hm]
  simp [mul_sub, sum_sub_distrib]

set_option maxHeartbeats 1200000 in
theorem projection (hA : Nat.card A = 25) (f : A →* G) (hf : Fusion f)
    (m : Irr G → Irr A → ℕ)
    (hm : ∀ χ i, 25 * (m χ i : ℂ) = ∑ x : A, χ (f x) * starRingEnd ℂ (i x))
    (i : Irr A) (y : A) :
    ∑ χ : Irr G, (((m χ Irr.one : ℤ) - m χ i : ℤ) : ℂ) * starRingEnd ℂ (χ (f y)) =
      2 - starRingEnd ℂ (i y) - i y := by
  apply mul_left_cancel₀ (by norm_num : (25 : ℂ) ≠ 0)
  rw [mul_sum]
  simp_rw [← mul_assoc, difference_expansion f m hm i, sum_mul]
  rw [sum_comm]
  let δ (x : A) := 1 - starRingEnd ℂ (i x)
  have he (x : A) : (∑ χ : Irr G,
      χ (f x) * (1 - starRingEnd ℂ (i x)) * starRingEnd ℂ (χ (f y))) =
      (if x = y then 25 * δ x else 0) + (if x = y⁻¹ then 25 * δ x else 0) := by
    by_cases hx : x = 1
    · subst x
      simp [δ, value_one hA]
    have he' (χ : Irr G) : χ (f x) * (1 - starRingEnd ℂ (i x)) * starRingEnd ℂ (χ (f y)) =
        χ (f x) * starRingEnd ℂ (χ (f y)) * δ x := by unfold δ; ring
    simp_rw [he']
    rw [← sum_mul, hf x y hx, add_mul, ite_mul, ite_mul, zero_mul]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, δ, inv_value]
  simp
  ring

end Erdos1160.OddPlane
