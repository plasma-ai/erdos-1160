module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Erdos1160.Higman

variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A linearly independent finite family of linear maps stays independent
after extending scalars. Contracting a relation against linear functionals
on the extension field recovers relations over the original field. -/
theorem linearIndependent_baseChange_maps {I : Type*} [Fintype I]
    (f : I → V →ₗ[K] W) (hf : LinearIndependent K f) :
    LinearIndependent L (fun i => (f i).baseChange L) := by
  classical
  have hK := (Fintype.linearIndependent_iff (R := K)).mp hf
  refine (Fintype.linearIndependent_iff (R := L) (v := fun j => (f j).baseChange L)).mpr ?_
  intro a ha i
  apply (Module.forall_dual_apply_eq_zero_iff K (a i)).mp
  intro φ
  apply hK (fun j => φ (a j)) _ i
  ext x
  have hx := DFunLike.congr_fun ha (1 ⊗ₜ[K] x)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.zero_apply] at hx
  have hφ := congrArg (fun z => TensorProduct.lid K W (φ.rTensor W z)) hx
  let contract : L ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap.comp (φ.rTensor W)
  change contract (∑ j, a j ⊗ₜ[K] f j x) = contract 0 at hφ
  have hc (j : I) : contract (a j ⊗ₜ[K] f j x) = φ (a j) • f j x := by
    change (TensorProduct.lid K W : K ⊗[K] W → W) (φ (a j) ⊗ₜ[K] f j x) = _
    exact TensorProduct.lid_tmul _ _
  simpa only [map_sum, map_zero, hc, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply] using hφ

/-- Linear maps that intertwine two given automorphisms. -/
def intertwiningMaps (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) : Submodule K (V →ₗ[K] W) where
  carrier := {f | ∀ x, B (f x) = f (A x)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x
    change ∀ z, B (f z) = f (A z) at hf
    change ∀ z, B (g z) = g (A z) at hg
    simp only [LinearMap.add_apply, map_add, hf, hg]
  smul_mem' := by
    intro a f hf x
    change ∀ z, B (f z) = f (A z) at hf
    simp only [LinearMap.smul_apply, map_smul, hf]

/-- Evaluating an intertwiner on cyclic generators determines the map. -/
theorem finrank_intertwiningMaps_le_of_cyclicGenerators [Module.Finite K W]
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) {c : ℕ} (seeds : Fin c → V)
    (hgen : Submodule.span K (Set.range (fun p : Fin c × ℕ => (A ^ p.2) (seeds p.1))) = ⊤) :
    Module.finrank K (intertwiningMaps A B) ≤ c * Module.finrank K W := by
  classical
  let S := intertwiningMaps A B
  let eval : S →ₗ[K] (Fin c → W) :=
    LinearMap.pi fun i => (LinearMap.applyₗ (R := K) (seeds i)).comp S.subtype
  have heval : Function.Injective eval := by
    intro f g he
    apply Subtype.ext
    apply LinearMap.ext_on_range hgen
    rintro ⟨i, n⟩
    induction n with
    | zero =>
      have hi : f.val (seeds i) = g.val (seeds i) := congrFun he i
      simpa using hi
    | succ n ih =>
      have hf (x) : B (f.val x) = f.val (A x) := f.property x
      have hg (x) : B (g.val x) = g.val (A x) := g.property x
      change f.val ((A ^ (n + 1)) (seeds i)) = g.val ((A ^ (n + 1)) (seeds i))
      change f.val ((A ^ n) (seeds i)) = g.val ((A ^ n) (seeds i)) at ih
      simp only [pow_succ', LinearEquiv.mul_apply, ← hf, ← hg, ih]
  refine (LinearMap.finrank_le_finrank_of_injective heval).trans_eq ?_
  rw [Module.finrank_pi_fintype K]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

set_option maxHeartbeats 1000000 in
/-- If cyclic generators exist after extending scalars, they still bound the
dimension of the intertwiner space over the original field. -/
theorem finrank_intertwiningMaps_le_of_baseChange [Module.Finite K V] [Module.Finite K W]
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) {c : ℕ} (seeds : Fin c → L ⊗[K] V)
    (hgen : Submodule.span L (Set.range (fun p : Fin c × ℕ =>
      (A.baseChange K L V V ^ p.2) (seeds p.1))) = ⊤) :
    Module.finrank K (intertwiningMaps A B) ≤ c * Module.finrank K W := by
  classical
  let A' := A.baseChange K L V V
  let B' := B.baseChange K L W W
  let S := intertwiningMaps A B
  let S' := intertwiningMaps A' B'
  let : Module.Finite L (L ⊗[K] V) := Module.Finite.base_change K L V
  let : Module.Finite L (L ⊗[K] W) := Module.Finite.base_change K L W
  let : Module.Finite L (L ⊗[K] V →ₗ[L] L ⊗[K] W) := LinearMap.finiteDimensional
  let : Module.Finite L S' := Module.Finite.of_injective S'.subtype Subtype.val_injective
  let s := Module.finBasis K S
  let F (i : Fin (Module.finrank K S)) := (s i).val.baseChange L
  have hF : LinearIndependent L F :=
    linearIndependent_baseChange_maps (fun i => (s i).val)
      (s.linearIndependent.map' S.subtype S.ker_subtype)
  have hFmem (i) : F i ∈ S' := by
    have hi (x : V) : B ((s i).val x) = (s i).val (A x) := (s i).property x
    have he : B.toLinearMap.comp (s i).val = (s i).val.comp A.toLinearMap :=
      LinearMap.ext hi
    have hbe := congrArg (LinearMap.baseChange L) he
    simp only [LinearMap.baseChange_comp] at hbe
    intro x
    exact DFunLike.congr_fun hbe x
  let F' (i : Fin (Module.finrank K S)) : S' := ⟨F i, hFmem i⟩
  have hF' : LinearIndependent L F' := LinearIndependent.of_comp S'.subtype hF
  have hd : Module.finrank K S ≤ Module.finrank L S' := by
    simpa only [Fintype.card_fin] using hF'.fintype_card_le_finrank
  change Module.finrank K S ≤ _
  refine hd.trans ?_
  have hs := finrank_intertwiningMaps_le_of_cyclicGenerators A' B' seeds hgen
  simpa only [Module.finrank_baseChange] using hs

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_intertwiningMaps_le_of_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_intertwiningMaps_le_of_baseChange
