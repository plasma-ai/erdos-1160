module

public import Erdos1160.HigmanInvariantKernelCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

theorem exists_quadraticCoordinateMap {d e : ℕ}
    (f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin e → ZMod 2)) :
    ∃ L : (Idx d → ZMod 2) →ₗ[ZMod 2] (Idx e → ZMod 2),
      ∀ v, L (quadraticCoordinates v) = quadraticCoordinates (f v) := by
  let D := Fintype.card (Idx e)
  let E : (Idx e → ZMod 2) ≃ₗ[ZMod 2] (Fin D → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin (Idx e)).symm
  let b (p : Idx e) : Fin D → ZMod 2 := E (Pi.single p 1)
  have hb (v : Fin e → ZMod 2) : quad b v = E (quadraticCoordinates v) := by
    rw [← coefficientLinearMap_quadraticCoordinates b v]
    exact LinearMap.congr_fun (coefficientLinearMap_of_single E.toLinearMap) _
  let q := (betaBilin b).toQuadraticMap.comp f
  refine ⟨E.symm.toLinearMap.comp (coefficientLinearMap (decode q)), fun v => ?_⟩
  rw [LinearMap.comp_apply, coefficientLinearMap_quadraticCoordinates, quad_decode_quadratic]
  change E.symm (quad b (f v)) = _
  rw [hb, E.symm_apply_apply]

/-- The map on universal quadratic coordinates induced by a binary linear map. -/
noncomputable def quadraticCoordinateMap {d e : ℕ}
    (f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin e → ZMod 2)) :
    (Idx d → ZMod 2) →ₗ[ZMod 2] (Idx e → ZMod 2) :=
  (exists_quadraticCoordinateMap f).choose

theorem quadraticCoordinateMap_apply {d e : ℕ}
    (f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin e → ZMod 2)) (v : Fin d → ZMod 2) :
    quadraticCoordinateMap f (quadraticCoordinates v) = quadraticCoordinates (f v) :=
  (exists_quadraticCoordinateMap f).choose_spec v

theorem quadraticCoordinateMap_comp {d e m : ℕ}
    (g : (Fin e → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin e → ZMod 2)) :
    quadraticCoordinateMap (g.comp f) = (quadraticCoordinateMap g).comp (quadraticCoordinateMap f) := by
  apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
  intro v
  simp only [quadraticCoordinateMap_apply, LinearMap.comp_apply]

theorem quadraticCoordinateMap_id (d : ℕ) :
    quadraticCoordinateMap (LinearMap.id : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) =
      LinearMap.id := by
  apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
  intro v
  simp only [quadraticCoordinateMap_apply, LinearMap.id_coe, id_eq]

/-- An injective binary linear map induces an injection on quadratic coordinates. -/
theorem quadraticCoordinateMap_injective_of_injective {d e : ℕ}
    (f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin e → ZMod 2)) (hf : Function.Injective f) :
    Function.Injective (quadraticCoordinateMap f) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have he := congrArg quadraticCoordinateMap hg
  rw [quadraticCoordinateMap_comp, quadraticCoordinateMap_id] at he
  have hleft : Function.LeftInverse (quadraticCoordinateMap g) (quadraticCoordinateMap f) :=
    fun v => LinearMap.congr_fun he v
  exact hleft.injective

/-- Quadratic coordinates drawn from the fixed subspace give a full copy of
its own quadratic coordinate space. -/
theorem quadratic_fixed_finrank_lower {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    f * (f + 1) / 2 ≤ Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).ker := by
  let F := (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let f := Module.finrank (ZMod 2) F
  let E := quadraticCoordinateEquiv A
  change f * (f + 1) / 2 ≤ Module.finrank (ZMod 2) (E.toLinearMap - LinearMap.id).ker
  let e : F ≃ₗ[ZMod 2] (Fin f → ZMod 2) := (Module.finBasis (ZMod 2) F).equivFun
  let i := F.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  have hfix (v : Fin f → ZMod 2) : A (i v) = i v := by
    have hv := LinearMap.mem_ker.mp (e.symm v).property
    exact sub_eq_zero.mp hv
  have hle : (quadraticCoordinateMap i).range ≤ (E.toLinearMap - LinearMap.id).ker := by
    apply LinearMap.range_le_ker_iff.mpr
    apply LinearMap.ext_on_range (span_range_quadraticCoordinates f)
    intro v
    change E (quadraticCoordinateMap i (quadraticCoordinates v)) -
      quadraticCoordinateMap i (quadraticCoordinates v) = 0
    rw [quadraticCoordinateMap_apply, quadraticCoordinateEquiv_apply, hfix, sub_self]
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (quadraticCoordinateMap_injective_of_injective i hi),
    Module.finrank_fintype_fun_eq_card, card_idx] at hdim
  exact hdim

/-- The lifted nonfixed rank is at most the ambient quadratic dimension
minus the quadratic dimension of the original fixed space. -/
theorem quadratic_rank_add_fixed_bound {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range +
      f * (f + 1) / 2 ≤ d * (d + 1) / 2 := by
  dsimp only
  have h := LinearMap.finrank_range_add_finrank_ker ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id)
  rw [Module.finrank_fintype_fun_eq_card, card_idx] at h
  rw [← h]
  apply Nat.add_le_add_left
  exact quadratic_fixed_finrank_lower A

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadratic_rank_add_fixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadratic_rank_add_fixed_bound
