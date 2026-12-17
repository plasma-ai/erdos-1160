module

public import Erdos1160.HigmanQuadraticOrbit
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- The multiplication correction as a bilinear map on the binary coordinates. -/
def betaBilin (b : Idx d → Fin k → ZMod 2) :
    LinearMap.BilinMap (ZMod 2) (Fin d → ZMod 2) (Fin k → ZMod 2) :=
  (AddMonoidHom.mk' (fun v => (AddMonoidHom.mk' (beta b v) (beta_add_right b v)).toZModLinearMap 2)
    (fun x y => LinearMap.ext fun w => beta_add_left b x y w)).toZModLinearMap 2

private theorem betaBilin_apply (b : Idx d → Fin k → ZMod 2) (v w : Fin d → ZMod 2) :
    betaBilin b v w = beta b v w := rfl

/-- Decoding a binary quadratic map gives its coefficients in the ordered standard basis. -/
theorem quad_decode_quadratic (Q : QuadraticMap (ZMod 2) (Fin d → ZMod 2) (Fin k → ZMod 2)) :
    quad (decode Q) = Q := by
  let basis := Pi.basisFun (ZMod 2) (Fin d)
  have he : betaBilin (decode Q) = Q.toBilin basis := by
    apply LinearMap.ext_basis basis basis
    intro i j
    rw [QuadraticMap.toBilin_apply]
    simp only [basis, Pi.basisFun_apply, betaBilin_apply, beta_single]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.le, hij.ne, decode, QuadraticMap.polar]
    · simp [decode]
    · simp [not_le.mpr hji, hji.ne', not_lt.mpr hji.le]
  funext v
  have hv := congrArg (fun C : LinearMap.BilinMap (ZMod 2) _ _ => C v v) he
  change quad (decode Q) v = (Q.toBilin basis).toQuadraticMap v at hv
  simpa only [QuadraticMap.toQuadraticMap_toBilin] using hv

/-- The values of a binary quadratic map span the same space as its coefficients. -/
theorem span_range_quad_eq (b : Idx d → Fin k → ZMod 2) :
    Submodule.span (ZMod 2) (Set.range (quad b)) = Submodule.span (ZMod 2) (Set.range b) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    have hv : quad b v = ∑ p : Idx d, (v p.1.1 * v p.1.2) • b p := by
      funext i
      simp only [quad, beta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hv]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · exact Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact b_mem_span b p)

/-- The two independent groups of additive coordinate changes. -/
abbrev BinaryCoordinateChange (d k : ℕ) : Type :=
  Multiplicative (AddAut (Fin d → ZMod 2) × AddAut (Fin k → ZMod 2))

/-- Coefficient families whose values span the central coordinate space. -/
abbrev SpanningFamily (d k : ℕ) : Type := {b : Idx d → Fin k → ZMod 2 // Spans b}

/-- Decode the quadratic map after an additive change of its source and target. -/
def changedFamily (g : BinaryCoordinateChange d k) (b : Idx d → Fin k → ZMod 2) :
    Idx d → Fin k → ZMod 2 :=
  decode ((g.toAdd.2.toAddMonoidHom.toZModLinearMap 2).compQuadraticMap
    ((betaBilin b).toQuadraticMap.comp (g.toAdd.1.symm.toAddMonoidHom.toZModLinearMap 2)))

private theorem quad_changedFamily (g : BinaryCoordinateChange d k) (b : Idx d → Fin k → ZMod 2)
    (v : Fin d → ZMod 2) : quad (changedFamily g b) v = g.toAdd.2 (quad b (g.toAdd.1.symm v)) := by
  unfold changedFamily
  rw [quad_decode_quadratic]
  rfl

/-- Changes of binary coordinates preserve the spanning condition. -/
theorem changedFamily_spans (g : BinaryCoordinateChange d k) {b : Idx d → Fin k → ZMod 2}
    (hb : Spans b) : Spans (changedFamily g b) := by
  let f := g.toAdd.2.toAddMonoidHom.toZModLinearMap 2
  have hr : Set.range (quad (changedFamily g b)) = f '' Set.range (quad b) := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨quad b (g.toAdd.1.symm v), ⟨g.toAdd.1.symm v, rfl⟩, (quad_changedFamily g b v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨g.toAdd.1 v, ?_⟩
      rw [quad_changedFamily, AddEquiv.symm_apply_apply]
      rfl
  unfold Spans at hb ⊢
  rw [← span_range_quad_eq, hr, ← Submodule.map_span, span_range_quad_eq, hb, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr g.toAdd.2.surjective

private theorem quad_injective : Function.Injective (quad (d := d) (k := k)) := by
  intro a b h
  rw [← decode_quad a, ← decode_quad b, h]

instance : MulAction (BinaryCoordinateChange d k) (SpanningFamily d k) where
  smul g b := ⟨changedFamily g b.val, changedFamily_spans g b.property⟩
  one_smul b := by
    apply Subtype.ext
    apply quad_injective
    funext v
    change quad (changedFamily 1 b.val) v = quad b.val v
    rw [quad_changedFamily]
    rfl
  mul_smul g h b := by
    apply Subtype.ext
    apply quad_injective
    funext v
    change quad (changedFamily (g * h) b.val) v =
      quad (changedFamily g (changedFamily h b.val)) v
    simp only [quad_changedFamily]
    rfl

/-- The action changes the source and target of the quadratic map. -/
theorem quad_smul (g : BinaryCoordinateChange d k) (b : SpanningFamily d k) (v : Fin d → ZMod 2) :
    quad (g • b).val v = g.toAdd.2 (quad b.val (g.toAdd.1.symm v)) :=
  quad_changedFamily g b.val v

/-- Two spanning families give isomorphic groups exactly when they lie in the same orbit. -/
theorem nonempty_mulEquiv_iff_exists_smul_eq (b b' : SpanningFamily d k) :
    Nonempty (HG b.val ≃* HG b'.val) ↔ ∃ g : BinaryCoordinateChange d k, g • b = b' := by
  rw [nonempty_mulEquiv_iff_quad_equiv b.property b'.property]
  constructor
  · rintro ⟨A, B, h⟩
    refine ⟨Multiplicative.ofAdd (A, B), ?_⟩
    apply Subtype.ext
    apply quad_injective
    funext v
    rw [quad_smul]
    change B (quad b.val (A.symm v)) = _
    rw [h, AddEquiv.apply_symm_apply]
  · rintro ⟨g, rfl⟩
    refine ⟨g.toAdd.1, g.toAdd.2, fun v => ?_⟩
    rw [quad_smul, AddEquiv.symm_apply_apply]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.nonempty_mulEquiv_iff_exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.nonempty_mulEquiv_iff_exists_smul_eq
