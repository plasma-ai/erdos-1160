module

public import Erdos1160.HigmanLinearStabilizer
public import Erdos1160.HigmanQuadraticAction
public import Erdos1160.HigmanQuadraticCoordinateSpan

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A coordinate change fixes a spanning family precisely when the induced
actions on the quadratic coordinates and the target intertwine its linear map. -/
theorem smul_eq_iff_coefficient_stabilizes {d k : ℕ} (g : BinaryCoordinateChange d k)
    (b : SpanningFamily d k) (A : (Idx d → ZMod 2) ≃ₗ[ZMod 2] (Idx d → ZMod 2))
    (hA : ∀ v, A (quadraticCoordinates v) = quadraticCoordinates (g.toAdd.1 v)) :
    g • b = b ↔ ∀ x, g.toAdd.2 (coefficientLinearMap b.val x) = coefficientLinearMap b.val (A x) := by
  let f := coefficientLinearMap b.val
  let B := g.toAdd.2.toAddMonoidHom.toZModLinearMap 2
  constructor
  · intro hb
    have h : B.comp f = f.comp A.toLinearMap := by
      apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
      intro v
      change g.toAdd.2 (f (quadraticCoordinates v)) = f (A (quadraticCoordinates v))
      rw [hA]
      simp only [f, coefficientLinearMap_quadraticCoordinates]
      have he := quad_smul g b (g.toAdd.1 v)
      rw [hb, AddEquiv.symm_apply_apply] at he
      exact he.symm
    exact fun x => LinearMap.congr_fun h x
  · intro h
    apply Subtype.ext
    rw [← decode_quad (g • b).val, ← decode_quad b.val]
    refine congrArg decode (funext fun v => ?_)
    rw [quad_smul]
    have hv := h (quadraticCoordinates (g.toAdd.1.symm v))
    rw [hA] at hv
    simpa only [coefficientLinearMap_quadraticCoordinates, AddEquiv.apply_symm_apply] using hv

/-- The action stabilizer of a spanning family has one element for each
first-coordinate automorphism preserving its linearized kernel. -/
noncomputable def coordinateStabilizerEquivKernelStabilizer {d k : ℕ} (b : SpanningFamily d k)
    (U : AddAut (Fin d → ZMod 2) → (Idx d → ZMod 2) ≃ₗ[ZMod 2] (Idx d → ZMod 2))
    (hU : ∀ A v, U A (quadraticCoordinates v) = quadraticCoordinates (A v)) :
    MulAction.stabilizer (BinaryCoordinateChange d k) b ≃
      {A : AddAut (Fin d → ZMod 2) //
        (coefficientLinearMap b.val).ker.map (U A).toLinearMap = (coefficientLinearMap b.val).ker} := by
  let f := coefficientLinearMap b.val
  have hf : Function.Surjective f := (coefficientLinearMap_surjective_iff _).mpr b.property
  have hfix (g : MulAction.stabilizer (BinaryCoordinateChange d k) b) (x : Idx d → ZMod 2) :
      g.val.toAdd.2 (f x) = f (U g.val.toAdd.1 x) :=
    (smul_eq_iff_coefficient_stabilizes g.val b _ (hU _)).mp
      (MulAction.mem_stabilizer_iff.mp g.property) x
  let project (g : MulAction.stabilizer (BinaryCoordinateChange d k) b) :
      {A : AddAut (Fin d → ZMod 2) // f.ker.map (U A).toLinearMap = f.ker} := by
    let C := g.val.toAdd.2
    let B := LinearEquiv.ofBijective (C.toAddMonoidHom.toZModLinearMap 2) C.bijective
    exact ⟨g.val.toAdd.1, (exists_linearEquiv_lift_iff f hf _).mp ⟨B, hfix g⟩⟩
  apply Equiv.ofBijective project
  constructor
  · intro g g' he
    have hA : g.val.toAdd.1 = g'.val.toAdd.1 := congrArg Subtype.val he
    have hB : g.val.toAdd.2 = g'.val.toAdd.2 := by
      apply AddEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := hf y
      rw [hfix g, hfix g', hA]
    apply Subtype.ext
    exact Multiplicative.toAdd.injective (Prod.ext hA hB)
  · rintro ⟨A, hA⟩
    obtain ⟨B, hB⟩ := (exists_linearEquiv_lift_iff f hf (U A)).mpr hA
    let g : BinaryCoordinateChange d k := Multiplicative.ofAdd (A, B.toAddEquiv)
    have hg : g • b = b := (smul_eq_iff_coefficient_stabilizes g b _ (hU A)).mpr hB
    exact ⟨⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩, Subtype.ext rfl⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.smul_eq_iff_coefficient_stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.smul_eq_iff_coefficient_stabilizes

/-- info: 'Erdos1160.Higman.coordinateStabilizerEquivKernelStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.coordinateStabilizerEquivKernelStabilizer
