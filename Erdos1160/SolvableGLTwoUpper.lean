module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Solvable subgroups containing the upper transvections
-/

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace Erdos1160

variable {F : Type*} [Field F]

/-- Upper transvections form an additive copy of the field. -/
def upperTransvectionHom (F : Type*) [Field F] : Multiplicative F →* GL (Fin 2) F where
  toFun t := SpecialLinearGroup.toGL
    (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) t.toAdd)
  map_one' := by simp
  map_mul' := fun s t => by
    change SpecialLinearGroup.toGL (SpecialLinearGroup.transvection _ (s.toAdd + t.toAdd)) = _
    simp only [SpecialLinearGroup.transvection_add, map_mul]

private abbrev upperTransvectionGL (t : F) : GL (Fin 2) F :=
  upperTransvectionHom F (Multiplicative.ofAdd t)

private def lowerTransvectionGL (t : F) : GL (Fin 2) F :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) t)

@[simp] private theorem upperTransvectionGL_apply (t : F) (i j : Fin 2) :
    (upperTransvectionGL t).val i j = (1 + Matrix.single 0 1 t : Matrix (Fin 2) (Fin 2) F) i j := rfl

@[simp] private theorem lowerTransvectionGL_apply (t : F) (i j : Fin 2) :
    (lowerTransvectionGL t).val i j = (1 + Matrix.single 1 0 t : Matrix (Fin 2) (Fin 2) F) i j := rfl

theorem upperTransvectionHom_injective (F : Type*) [Field F] :
    Function.Injective (upperTransvectionHom F) := by
  intro s t h
  apply Multiplicative.toAdd.injective
  have he := congrArg (fun g : GL (Fin 2) F => g.val 0 1) h
  change (upperTransvectionGL s.toAdd).val 0 1 = (upperTransvectionGL t.toAdd).val 0 1 at he
  simpa using he

private theorem gl_two_mul_apply (g h : GL (Fin 2) F) (i j : Fin 2) :
    (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lower_mem_of_upper_and_entry_ne_zero
    (H : Subgroup (GL (Fin 2) F)) (hUpper : ∀ t : F, upperTransvectionGL t ∈ H)
    (g : GL (Fin 2) F) (hg : g ∈ H) (hc : g.val 1 0 ≠ 0) (t : F) :
    lowerTransvectionGL t ∈ H := by
  let w := upperTransvectionGL (-(g.val 0 0 / g.val 1 0)) *
    g * upperTransvectionGL (-(g.val 1 1 / g.val 1 0))
  have hw : w ∈ H := H.mul_mem (H.mul_mem (hUpper _) hg) (hUpper _)
  have h00 : w.val 0 0 = 0 := by
    simp [w, gl_two_mul_apply]
    field_simp
    simp
  have h10 : w.val 1 0 = g.val 1 0 := by
    simp [w, gl_two_mul_apply]
  have h11 : w.val 1 1 = 0 := by
    simp [w, gl_two_mul_apply]
    field_simp
    simp
  have heq : w * upperTransvectionGL (t * w.val 0 1 / w.val 1 0) =
      lowerTransvectionGL t * w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gl_two_mul_apply, h00, h11]
    field_simp [h10, hc]
  have hconj := (eq_mul_inv_iff_mul_eq).2 heq.symm
  exact hconj ▸ H.mul_mem (H.mul_mem hw (hUpper _)) (H.inv_mem hw)

private theorem gl_two_lower_entry_zero_of_solvable
    (H : Subgroup (GL (Fin 2) F)) [Group.IsSolvable H]
    {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1)
    (hUpper : ∀ t : F, upperTransvectionGL t ∈ H)
    (g : GL (Fin 2) F) (hg : g ∈ H) : g.val 1 0 = 0 := by
  by_contra hc
  have hLower := lower_mem_of_upper_and_entry_ne_zero H hUpper g hg hc
  have hSL (s : SL(2, F)) : SpecialLinearGroup.toGL s ∈ H := by
    apply Matrix.SL2.transvection_induction (fun s => SpecialLinearGroup.toGL s ∈ H) _ _ s
    · intro i j hij t
      fin_cases i
      · have hj : j = 1 := by fin_cases j <;> tauto
        subst j
        exact hUpper t
      · have hj : j = 0 := by fin_cases j <;> tauto
        subst j
        exact hLower t
    · intro A B hA hB
      simpa only [map_mul] using H.mul_mem hA hB
  let f : SL(2, F) →* H := SpecialLinearGroup.toGL.codRestrict H hSL
  let : Group.IsSolvable SL(2, F) := Group.isSolvable_of_isSolvable_injective
    (f := f) (fun s t h => SpecialLinearGroup.toGL_injective (congrArg Subtype.val h))
  let : Nontrivial SL(2, F) := ⟨⟨SpecialLinearGroup.transvection
    (show (0 : Fin 2) ≠ 1 by decide) 1, 1, fun h => by
      have hv := congrArg (fun s : SL(2, F) => s.val 0 1) h
      simp [SpecialLinearGroup.transvection_coe] at hv⟩⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial SL(2, F)).ne
    (Matrix.SL2.commutator_eq_top ha hasq)

/-- A solvable subgroup of the two-dimensional general linear group over
a prime field of size at least five normalizes the upper transvection group
if it contains it. -/
theorem solvable_subgroup_le_normalizer_of_upper {p : ℕ} [Fact p.Prime]
    (H : Subgroup (GL (Fin 2) (ZMod p))) [Group.IsSolvable H] (hp5 : 5 ≤ p)
    (hU : (upperTransvectionHom (ZMod p)).range ≤ H) :
    H ≤ Subgroup.normalizer ((upperTransvectionHom (ZMod p)).range : Set _) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg k hk
  obtain ⟨t, rfl⟩ := hk
  have hUpper (s : ZMod p) : upperTransvectionGL s ∈ H :=
    hU ⟨Multiplicative.ofAdd s, rfl⟩
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp h)
  have ha : (2 : ZMod p) ≠ 0 := hsmall 2 (by decide) (by omega)
  have hasq : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro h
    apply hsmall 3 (by decide) (by omega)
    change (3 : ZMod p) = 0
    calc
      (3 : ZMod p) = 2 ^ 2 - 1 := by ring
      _ = 0 := by rw [h, sub_self]
  have hc := gl_two_lower_entry_zero_of_solvable H ha hasq hUpper g hg
  have hd : g.val 1 1 ≠ 0 := by
    intro h
    exact (Matrix.GeneralLinearGroup.det_ne_zero g) (by simp [Matrix.det_fin_two, hc, h])
  let s := g.val 0 0 * t.toAdd / g.val 1 1
  have heq : g * upperTransvectionGL t.toAdd = upperTransvectionGL s * g := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gl_two_mul_apply, hc, s]
    field_simp
    ring
  exact ⟨Multiplicative.ofAdd s, (eq_mul_inv_iff_mul_eq).2 heq.symm⟩

end Erdos1160

/-- info: 'Erdos1160.solvable_subgroup_le_normalizer_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_subgroup_le_normalizer_of_upper
