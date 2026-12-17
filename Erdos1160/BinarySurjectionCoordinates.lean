module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- A surjective binary linear map can be made the first coordinates of
a linear equivalence by adding coordinates for its kernel. -/
theorem exists_binary_coordinate_equiv_of_surjective {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    [FiniteDimensional 𝔽₂ V] {d r : ℕ} (hd : Module.finrank 𝔽₂ V = d)
    (f : V →ₗ[𝔽₂] (Fin r → 𝔽₂)) (hf : Function.Surjective f) :
    ∃ (hr : r ≤ d) (e : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)), ∀ v (i : Fin r), f v i = e v (Fin.castLE hr i) := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hfg (a : Fin r → 𝔽₂) : f (g a) = a := LinearMap.ext_iff.1 hg a
  let p : V →ₗ[𝔽₂] V := LinearMap.id - g.comp f
  have hp (v : V) : p v ∈ f.ker := by
    change f (v - g (f v)) = 0
    rw [map_sub, hfg, sub_self]
  let L := f.prod (p.codRestrict f.ker hp)
  let P : V ≃ₗ[𝔽₂] ((Fin r → 𝔽₂) × f.ker) :=
    { L with
      invFun := fun a => g a.1 + a.2
      left_inv := fun v => by
        change g (f v) + (v - g (f v)) = v
        rw [add_comm, sub_add_cancel]
      right_inv := by
        rintro ⟨a, b⟩
        have hab : f (g a + (b : V)) = a := by
          rw [map_add, hfg, LinearMap.mem_ker.mp b.property, add_zero]
        apply Prod.ext hab
        apply Subtype.ext
        change g a + (b : V) - g (f (g a + (b : V))) = b
        rw [hab, add_sub_cancel_left] }
  let s := Module.finrank 𝔽₂ f.ker
  have hsplit : r + s = d := by
    simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, s, hd] using
      P.finrank_eq.symm
  have hr : r ≤ d := by omega
  let Q := (LinearEquiv.refl 𝔽₂ (Fin r → 𝔽₂)).prodCongr (Module.finBasis 𝔽₂ f.ker).equivFun
  let A := LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) 𝔽₂ 𝔽₂
  let j := finSumFinEquiv.trans (finCongr hsplit)
  let R := LinearEquiv.funCongrLeft 𝔽₂ 𝔽₂ j.symm
  refine ⟨hr, P.trans (Q.trans (A.symm.trans R)), fun v i => ?_⟩
  have hi : j.symm (Fin.castLE hr i) = Sum.inl i := by
    apply j.injective
    rw [Equiv.apply_symm_apply]
    change Fin.castLE hr i = (finSumFinEquiv.trans (finCongr hsplit)) (Sum.inl i)
    rw [Equiv.trans_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  change f v i = A.symm (Q (P v)) (j.symm (Fin.castLE hr i))
  rw [hi, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl]
  rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binary_coordinate_equiv_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_coordinate_equiv_of_surjective
