module

public import Erdos1160.HigmanClassTwoBurnside
public import Erdos1160.HigmanCoefficientAction
public import Erdos1160.HigmanQuadraticLift
public import Erdos1160.HigmanSurjectionFibre

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

/-- The action of a binary change of basis on the quadratic coordinate space. -/
noncomputable def quadraticCoordinateEquiv {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    (Idx d → ZMod 2) ≃ₗ[ZMod 2] (Idx d → ZMod 2) :=
  (exists_quadraticCoordinateEquiv A).choose

theorem quadraticCoordinateEquiv_apply {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (v : Fin d → ZMod 2) :
    quadraticCoordinateEquiv A (quadraticCoordinates v) = quadraticCoordinates (A v) :=
  (exists_quadraticCoordinateEquiv A).choose_spec v

/-- A preserved kernel whose quotient is the prescribed binary target. -/
abbrev InvariantQuadraticKernel (d k : ℕ) (A : AddAut (Fin d → ZMod 2)) : Type :=
  {N : Submodule (ZMod 2) (Idx d → ZMod 2) //
    N.map (quadraticCoordinateEquiv A).toLinearMap = N ∧
      Nonempty (((Idx d → ZMod 2) ⧸ N) ≃ₗ[ZMod 2] (Fin k → ZMod 2))}

/-- Sum the invariant kernel counts over the source coordinate changes. -/
noncomputable def quadraticInvariantKernelSum (d k : ℕ) : ℕ := by
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  let : Fintype (AddAut (Fin d → ZMod 2)) := Fintype.ofFinite _
  exact ∑ A : AddAut (Fin d → ZMod 2), Nat.card (InvariantQuadraticKernel d k A)

private theorem card_binary_linearAut (k : ℕ) :
    Nat.card ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) = glCard k := by
  let V := Fin k → ZMod 2
  let e : (V ≃ₗ[ZMod 2] V) ≃ AddAut V :=
    { toFun := LinearEquiv.toAddEquiv
      invFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 2).map_smul }
      left_inv := fun f => LinearEquiv.ext fun _ => rfl
      right_inv := fun f => AddEquiv.ext fun _ => rfl }
  exact (Nat.card_congr e).trans (card_addAut_eq_glCard k)

open Classical in
/-- Counting preserved kernels removes the target automorphisms from the
Burnside sum. -/
theorem spanning_classes_mul_glCard_eq_invariantKernelSum (d k : ℕ) :
    #((spanning d k).image (hclass d k)) * glCard d = quadraticInvariantKernelSum d k := by
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  let : Finite (AddAut (Fin k → ZMod 2)) := finite_addAut k
  let : Fintype (AddAut (Fin d → ZMod 2)) := Fintype.ofFinite _
  let : Fintype (BinaryCoordinateChange d k) := Fintype.ofFinite _
  let B := SpanningFamily d k
  let G := BinaryCoordinateChange d k
  let X := AddAut (Fin d → ZMod 2)
  let V := Idx d → ZMod 2
  let W := Fin k → ZMod 2
  let S (b : B) := {A : X // (coefficientLinearMap b.val).ker.map (quadraticCoordinateEquiv A).toLinearMap =
    (coefficientLinearMap b.val).ker}
  let Q (A : X) := {f : V →ₗ[ZMod 2] W // Function.Surjective f ∧
    f.ker.map (quadraticCoordinateEquiv A).toLinearMap = f.ker}
  let e₁ : (Σ g : G, MulAction.fixedBy B g) ≃ (Σ b : B, MulAction.stabilizer G b) :=
    { toFun := fun ⟨g,b⟩ => ⟨b.val,⟨g,MulAction.mem_stabilizer_iff.mpr b.property⟩⟩
      invFun := fun ⟨b,g⟩ => ⟨g.val,⟨b,MulAction.mem_stabilizer_iff.mp g.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : (Σ b : B, MulAction.stabilizer G b) ≃ (Σ b : B, S b) :=
    Equiv.sigmaCongrRight (fun b => coordinateStabilizerEquivKernelStabilizer b
      quadraticCoordinateEquiv quadraticCoordinateEquiv_apply)
  let R (A : X) := {b : B // (coefficientLinearMap b.val).ker.map (quadraticCoordinateEquiv A).toLinearMap =
    (coefficientLinearMap b.val).ker}
  let e₃ : (Σ b : B, S b) ≃ (Σ A : X, R A) :=
    { toFun := fun ⟨b,A⟩ => ⟨A.val,⟨b,A.property⟩⟩
      invFun := fun ⟨A,b⟩ => ⟨b.val,⟨A,b.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ef := spanningFamilyEquivSurjectiveLinearMap d k
  let e₄ (A : X) : R A ≃ Q A := Equiv.ofBijective (fun b =>
    ⟨coefficientLinearMap b.val.val,(ef b.val).property,b.property⟩) ⟨by
    intro b c h
    have he : coefficientLinearMap b.val.val = coefficientLinearMap c.val.val :=
      congrArg (fun q : Q A => q.val) h
    apply Subtype.ext
    apply ef.injective
    exact Subtype.ext he, by
    intro f
    let b := ef.symm ⟨f.val,f.property.1⟩
    have hb : coefficientLinearMap b.val = f.val := congrArg Subtype.val (ef.apply_symm_apply _)
    refine ⟨⟨b,?_⟩,Subtype.ext hb⟩
    rw [hb]
    exact f.property.2⟩
  let : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective
    (fun f : V →ₗ[ZMod 2] W => (f : V → W)) DFunLike.coe_injective
  let : ∀ A : X, Finite (Q A) := fun A => by
    dsimp only [Q]
    infer_instance
  have hsum : (∑ g : G, Nat.card (MulAction.fixedBy B g)) = ∑ A : X, Nat.card (Q A) := by
    rw [← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr (e₁.trans (e₂.trans (e₃.trans (Equiv.sigmaCongrRight e₄))))
  have hQ (A : X) : Nat.card (Q A) = Nat.card (InvariantQuadraticKernel d k A) * glCard k := by
    change Nat.card {f : V →ₗ[ZMod 2] W // Function.Surjective f ∧
      f.ker.map (quadraticCoordinateEquiv A).toLinearMap = f.ker} = _
    rw [card_surjectionsWithInvariantKernel, card_binary_linearAut]
  have hpos : 0 < glCard k := (card_addAut_eq_glCard k) ▸
    (Nat.card_pos (α := AddAut (Fin k → ZMod 2)))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = ∑ g : G, Nat.card (MulAction.fixedBy B g) := by
      rw [mul_assoc]
      exact spanning_classes_mul_glCard_eq_sum_fixedBy d k
    _ = ∑ A : X, Nat.card (Q A) := hsum
    _ = quadraticInvariantKernelSum d k * glCard k := by
      simp only [hQ, ← sum_mul]
      rfl

/-- The class count is a sum of averages of invariant subspace counts. -/
theorem central_elementary_square_count_eq_invariantKernelSum (n : ℕ) :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ n) =
      ∑ d ∈ range (n + 1), quadraticInvariantKernelSum d (n - d) / glCard d := by
  classical
  rw [central_elementary_square_count_eq_sum]
  apply sum_congr rfl
  intro d _
  rw [← spanning_classes_mul_glCard_eq_invariantKernelSum]
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  have hpos : 0 < glCard d := (card_addAut_eq_glCard d) ▸
    (Nat.card_pos (α := AddAut (Fin d → ZMod 2)))
  exact (Nat.mul_div_cancel _ hpos).symm

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_elementary_square_count_eq_invariantKernelSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_count_eq_invariantKernelSum
