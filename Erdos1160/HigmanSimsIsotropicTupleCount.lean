module

public import Erdos1160.HigmanLeadingHyperplane
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# Isotropic tuple counts for binary alternating forms
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
open LinearMap (BilinForm)

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]

/-- An ordered tuple on which all evaluations of the form vanish. -/
abbrev SimsIsotropicTuple (B : BilinForm 𝔽₂ V) (t : ℕ) :=
  {v : Fin t → V // ∀ i j, B (v i) (v j) = 0}

/-- The scalar form is the wedge of two binary covectors. -/
def IsSimsDecomposableForm (B : BilinForm 𝔽₂ V) : Prop :=
  ∃ a b : Module.Dual 𝔽₂ V, ∀ x y, B x y = a x * b y - a y * b x

private theorem binary_exists_one (f : V →ₗ[𝔽₂] 𝔽₂) (hf : f ≠ 0) : ∃ y, f y = 1 := by
  by_contra! h
  apply hf
  ext y
  exact ((show ∀ z : 𝔽₂, z = 0 ∨ z = 1 by decide) (f y)).resolve_right (h y)

private theorem card_binary_hyperplane (f : V →ₗ[𝔽₂] 𝔽₂) (hf : f ≠ 0) :
    2 * Nat.card f.ker = Nat.card V := by
  obtain ⟨y, hy⟩ := binary_exists_one f hf
  have hs : Function.Surjective f := fun a => ⟨a • y, by simp [hy]⟩
  have e := f.quotKerEquivOfSurjective hs
  rw [f.ker.card_eq_card_quotient_mul_card, Nat.card_congr e.toEquiv, Nat.card_zmod, Nat.mul_comm]

private theorem double_radical_le_restricted [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (x : V) (hx : B x ≠ 0) :
    2 * Nat.card B.ker ≤ Nat.card (B.restrict (B x).ker).ker := by
  classical
  let H := (B x).ker
  let B' := B.restrict H
  let x' : H := ⟨x, hAlt.self_eq_zero x⟩
  have hx' : x' ∈ B'.ker := by
    apply LinearMap.ext
    intro y
    exact y.property
  let lift (z : B.ker) : H := ⟨z.val, by
    change B x z.val = 0
    rw [← hAlt.neg_eq z.val x, LinearMap.mem_ker.mp z.property, LinearMap.zero_apply, neg_zero]⟩
  have hlift (z : B.ker) : lift z ∈ B'.ker := by
    apply LinearMap.ext
    intro y
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp z.property) y.val
  let enc : Bool × B.ker → B'.ker := fun (b, z) =>
    if b then ⟨lift z + x', B'.ker.add_mem (hlift z) hx'⟩ else ⟨lift z, hlift z⟩
  have hval (b : Bool) (z : B.ker) :
      (((enc (b,z)).val : H) : V) = if b then z.val + x else z.val := by cases b <;> rfl
  have hdiff (z w : B.ker) (he : z.val + x = w.val) : False := by
    have h := congrArg B he
    rw [map_add, LinearMap.mem_ker.mp z.property, LinearMap.mem_ker.mp w.property, zero_add] at h
    exact hx h
  have hinj : Function.Injective enc := by
    rintro ⟨a, z⟩ ⟨b, w⟩ he
    have hv := congrArg (fun y : B'.ker => ((y.val : H) : V)) he
    change (((enc (a,z)).val : H) : V) = (((enc (b,w)).val : H) : V) at hv
    rw [hval, hval] at hv
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hv
    · exact Prod.ext rfl (Subtype.ext hv)
    · exact (hdiff _ _ hv.symm).elim
    · exact (hdiff _ _ hv).elim
    · exact Prod.ext rfl (Subtype.ext (add_right_cancel hv))
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  simpa only [Nat.card_prod, hb] using Nat.card_le_card_of_injective enc hinj

private theorem exists_nonradical (B : BilinForm 𝔽₂ V) (hB : B ≠ 0) : ∃ x, B x ≠ 0 := by
  by_contra! h
  exact hB (LinearMap.ext h)

private theorem four_radical_le [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt) (hB : B ≠ 0) :
    4 * Nat.card B.ker ≤ Nat.card V := by
  obtain ⟨x, hx⟩ := exists_nonradical B hB
  have h := (double_radical_le_restricted B hAlt x hx).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have he := card_binary_hyperplane (B x) hx
  omega

private theorem nonzero_restrict_of_not_wedge (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬ IsSimsDecomposableForm B) (x : V) (hx : B x ≠ 0) : B.restrict (B x).ker ≠ 0 := by
  intro hzero
  obtain ⟨v, hv⟩ := binary_exists_one (B x) hx
  refine hB ⟨B x, B v, alternating_eq_wedge_of_vanish_on_hyperplane (B x) B hAlt v hv ?_⟩
  intro u w hu hw
  exact congrArg (fun F : BilinForm 𝔽₂ (B x).ker => F ⟨u, hu⟩ ⟨w, hw⟩) hzero

private theorem sixteen_radical_le [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬ IsSimsDecomposableForm B) : 16 * Nat.card B.ker ≤ Nat.card V := by
  have hne : B ≠ 0 := by
    rintro rfl
    exact hB ⟨0, 0, by simp⟩
  obtain ⟨x, hx⟩ := exists_nonradical B hne
  have h := double_radical_le_restricted B hAlt x hx
  have h' := four_radical_le (B.restrict (B x).ker) (fun y => hAlt.self_eq_zero y.val)
    (nonzero_restrict_of_not_wedge B hAlt hB x hx)
  have he := card_binary_hyperplane (B x) hx
  omega

private def cons_isotropic (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt) {t : ℕ} (x : V)
    (v : SimsIsotropicTuple B t) (hx : ∀ j, B x (v.val j) = 0) : SimsIsotropicTuple B (t + 1) :=
  ⟨Fin.cons x v.val, by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact hAlt.self_eq_zero x
    · exact hx _
    · exact (hAlt.eq_iff).mpr (hx _)
    · exact v.property _ _⟩

private abbrev Nonradical (B : BilinForm 𝔽₂ V) := {x : V // B x ≠ 0}

private theorem card_isotropic_succ [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt) (t : ℕ) :
    letI := Fintype.ofFinite (Nonradical B)
    Nat.card (SimsIsotropicTuple B (t + 1)) =
      Nat.card B.ker * Nat.card (SimsIsotropicTuple B t) +
      ∑ x : Nonradical B, Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t) := by
  classical
  let : Fintype (Nonradical B) := Fintype.ofFinite _
  let F := (B.ker × SimsIsotropicTuple B t) ⊕
    (Σ x : Nonradical B, SimsIsotropicTuple (B.restrict (B x.val).ker) t)
  let split (v : SimsIsotropicTuple B (t + 1)) : F :=
    if hx : B (v.val 0) = 0 then
      .inl (⟨v.val 0, hx⟩, ⟨fun j => v.val j.succ, fun i j => v.property i.succ j.succ⟩)
    else .inr ⟨⟨v.val 0, hx⟩, ⟨fun j => ⟨v.val j.succ, v.property 0 j.succ⟩, fun i j => v.property i.succ j.succ⟩⟩
  let join : F → SimsIsotropicTuple B (t + 1)
    | .inl (x, v) => cons_isotropic B hAlt x.val v fun j => DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) _
    | .inr ⟨x, v⟩ => cons_isotropic B hAlt x.val ⟨fun j => (v.val j).val, v.property⟩ fun j => (v.val j).property
  have hleft (v : SimsIsotropicTuple B (t + 1)) : join (split v) = v := by
    dsimp only [split]
    split <;> apply Subtype.ext <;> funext i <;> exact Fin.cases rfl (fun _ => rfl) i
  have hright (z : F) : split (join z) = z := by
    rcases z with ⟨x,v⟩ | ⟨x,v⟩
    · change (if hx : B x.val = 0 then _ else _) = _
      rw [dite_eq_left (LinearMap.mem_ker.mp x.property)]
      rfl
    · change (if hx : B x.val = 0 then _ else _) = _
      rw [dite_eq_right x.property]
      rfl
  let e : SimsIsotropicTuple B (t+1) ≃ F := ⟨split, join, hleft, hright⟩
  exact (Nat.card_congr e).trans (by rw [Nat.card_sum, Nat.card_prod, Nat.card_sigma])

private theorem card_radical_add_nonradical [Finite V] (B : BilinForm 𝔽₂ V) :
    Nat.card B.ker + Nat.card (Nonradical B) = Nat.card V := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun x => x ∈ B.ker))

private theorem card_isotropic_zero (B : BilinForm 𝔽₂ V) : Nat.card (SimsIsotropicTuple B 0) ≤ 1 := by
  classical
  let : Subsingleton (SimsIsotropicTuple B 0) := inferInstance
  exact (Nat.card_le_card_of_injective (fun _ : SimsIsotropicTuple B 0 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq (by simp)

/-- A nonzero alternating form has at most three times the binary hyperplane
fraction of all ordered tuples. -/
theorem card_simsIsotropicTuple_mul_two_pow_le [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : B ≠ 0) (t : ℕ) : 2 ^ t * Nat.card (SimsIsotropicTuple B t) ≤ 3 * (Nat.card V) ^ t := by
  classical
  induction t with
  | zero =>
    simpa using (card_isotropic_zero B).trans (by decide : 1 ≤ 3)
  | succ t ih =>
    let : Fintype (Nonradical B) := Fintype.ofFinite _
    have hn (x : Nonradical B) : 2 ^ t * Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t) ≤
        Nat.card V ^ t := by
      have h := Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun v : Fin t → (B x.val).ker =>
        ∀ i j, B.restrict (B x.val).ker (v i) (v j) = 0))
      rw [Nat.card_fun, Nat.card_fin] at h
      exact (Nat.mul_le_mul_left _ h).trans_eq (by rw [← Nat.mul_pow, card_binary_hyperplane _ x.property])
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Nonradical B))) fun x _ => hn x
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
    rw [card_isotropic_succ B hAlt, pow_succ', pow_succ']
    have hr := Nat.mul_le_mul_left (Nat.card B.ker) ih
    have h := Nat.mul_le_mul_right (Nat.card V ^ t) (four_radical_le B hAlt hB)
    have he := congrArg (fun n => n * Nat.card V ^ t) (card_radical_add_nonradical B)
    nlinarith


/-- For a nondecomposable form, each nonradical first entry leaves a nonzero
form on its orthogonal hyperplane. -/
theorem card_simsIsotropicTuple_mul_four_pow_le [Finite V] (B : BilinForm 𝔽₂ V) (hAlt : B.IsAlt)
    (hB : ¬ IsSimsDecomposableForm B) (t : ℕ) :
    4 ^ t * Nat.card (SimsIsotropicTuple B t) ≤ 15 * (Nat.card V) ^ t := by
  classical
  induction t with
  | zero => simpa using (card_isotropic_zero B).trans (by decide : 1 ≤ 15)
  | succ t ih =>
    let : Fintype (Nonradical B) := Fintype.ofFinite _
    have hn (x : Nonradical B) : 4 ^ t * Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t) ≤
        3 * Nat.card V ^ t := by
      have h := card_simsIsotropicTuple_mul_two_pow_le (B.restrict (B x.val).ker) (fun y => hAlt.self_eq_zero y.val)
        (nonzero_restrict_of_not_wedge B hAlt hB x.val x.property) t
      calc
        _ = 2 ^ t * (2 ^ t * Nat.card (SimsIsotropicTuple (B.restrict (B x.val).ker) t)) := by
          rw [← Nat.mul_assoc, ← Nat.mul_pow]
        _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (by rw [Nat.mul_left_comm, ← Nat.mul_pow, card_binary_hyperplane _ x.property])
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Nonradical B))) fun x _ => hn x
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
    rw [card_isotropic_succ B hAlt, pow_succ', pow_succ']
    have hr := Nat.mul_le_mul_left (Nat.card B.ker) ih
    have h := Nat.mul_le_mul_right (Nat.card V ^ t) (sixteen_radical_le B hAlt hB)
    have he := congrArg (fun n => n * Nat.card V ^ t) (card_radical_add_nonradical B)
    nlinarith

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsIsotropicTuple_mul_four_pow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsIsotropicTuple_mul_four_pow_le
