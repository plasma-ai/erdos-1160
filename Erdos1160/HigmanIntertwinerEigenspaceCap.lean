module

public import Erdos1160.HigmanIntertwinerBaseChange
public import Erdos1160.HigmanLinearStabilizer
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [AddCommGroup W] [Module K W] [Module.Finite K W]

omit [Module.Finite K W] in
private theorem finrank_le_of_range_and_ker_bounds (f : V →ₗ[K] W) (m n : ℕ)
    (hr : Module.finrank K f.range ≤ m) (hk : Module.finrank K f.ker ≤ n) :
    Module.finrank K V ≤ m + n :=
  (LinearMap.finrank_range_add_finrank_ker f).symm.le.trans (Nat.add_le_add hr hk)

set_option maxHeartbeats 300000 in
/-- Passing to the quotient by a target eigenline loses at most one
source eigenspace in the intertwiner dimension. -/
private theorem finrank_intertwiningMaps_le_eigenline_step
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) (μ : K) (v : W) (hv0 : v ≠ 0)
    (hv' : B v = μ • v) :
    ∃ Bq : (W ⧸ Submodule.span K ({v} : Set W)) ≃ₗ[K] (W ⧸ Submodule.span K ({v} : Set W)),
      Module.finrank K (intertwiningMaps A B) ≤ Module.finrank K (intertwiningMaps A Bq) +
        Module.finrank K (Module.End.eigenspace A.toLinearMap μ) := by
  classical
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, zero_smul] at hv'
    exact hv0 (B.map_eq_zero_iff.mp hv')
  let S := Submodule.span K ({v} : Set W)
  have hSB : S.map B.toLinearMap = S := by
    change (Submodule.span K ({v} : Set W)).map B.toLinearMap = _
    rw [Submodule.map_span, Set.image_singleton]
    change Submodule.span K ({B v} : Set W) = S
    rw [hv', Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hμ0)]
  obtain ⟨Bq, hBq⟩ :=
    (exists_linearEquiv_lift_iff S.mkQ S.mkQ_surjective B).mpr (by rwa [Submodule.ker_mkQ])
  let P := intertwiningMaps A B
  let T := intertwiningMaps A Bq
  let L : P →ₗ[K] T :=
    ((LinearMap.compRight K S.mkQ).comp P.subtype).codRestrict T (fun f x => by
      change Bq (S.mkQ (f.val x)) = S.mkQ (f.val (A x))
      rw [hBq, f.property x])
  let N := A.toLinearMap - μ • (1 : Module.End K V)
  let E := N.range.dualAnnihilator
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv0
  have hSline {w : W} (hwS : w ∈ S) : B w = μ • w := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwS
    rw [map_smul, hv', smul_comm]
  have hφinj : Set.InjOn φ S := by
    intro w hwS w' hwS' h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hwS
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwS'
    simp only [map_smul, hφ, smul_eq_mul, mul_one] at h
    rw [h]
  have hker (f : L.ker) (x : V) : f.val.val x ∈ S := by
    have hx : (L f.val).val x = 0 := by
      rw [LinearMap.mem_ker.mp f.property]
      rfl
    change S.mkQ (f.val.val x) = 0 at hx
    have hm : f.val.val x ∈ S.mkQ.ker := LinearMap.mem_ker.mpr hx
    simpa only [Submodule.ker_mkQ] using hm
  let J : L.ker →ₗ[K] E :=
    ((LinearMap.compRight K φ).comp (P.subtype.comp L.ker.subtype)).codRestrict E (fun f => by
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro w ⟨x, rfl⟩
      change φ (f.val.val (N x)) = 0
      have hz : f.val.val (N x) = 0 := by
        simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, sub_eq_zero]
        exact (f.val.property x).symm.trans (hSline (hker f x))
      rw [hz, map_zero])
  have hJ : Function.Injective J := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    ext x
    apply hφinj (hker f x) (hker g x)
    exact congrArg (fun z : E => z.val x) h
  have hEdim : Module.finrank K E = Module.finrank K (Module.End.eigenspace A.toLinearMap μ) := by
    have he := Subspace.finrank_add_finrank_dualAnnihilator_eq N.range
    have hn := LinearMap.finrank_range_add_finrank_ker N
    have hk : N.ker = Module.End.eigenspace A.toLinearMap μ := by
      ext x
      simp only [N, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]
    change Module.finrank K N.range + Module.finrank K E = _ at he
    rw [hk] at hn
    exact Nat.add_left_cancel (he.trans hn.symm)
  have hLrange : Module.finrank K L.range ≤ Module.finrank K T := Submodule.finrank_le _
  have hLker : Module.finrank K L.ker ≤ Module.finrank K (Module.End.eigenspace A.toLinearMap μ) :=
    (LinearMap.finrank_le_finrank_of_injective hJ).trans_eq hEdim
  change ∃ C : (W ⧸ S) ≃ₗ[K] (W ⧸ S),
    Module.finrank K P ≤ Module.finrank K (intertwiningMaps A C) +
      Module.finrank K (Module.End.eigenspace A.toLinearMap μ)
  refine ⟨Bq, ?_⟩
  change Module.finrank K P ≤ Module.finrank K T +
    Module.finrank K (Module.End.eigenspace A.toLinearMap μ)
  let : Module.Finite K P := Module.Finite.of_injective P.subtype Subtype.val_injective
  apply finrank_le_of_range_and_ker_bounds (K := K) (V := P) (W := T) L
  · exact hLrange
  · exact hLker

/-- Over an algebraically closed field, a uniform cap on the dimensions
of the source eigenspaces bounds the intertwiner space. Each target
eigenline contributes at most the cap. -/
theorem finrank_intertwiningMaps_le_of_eigenspace_cap [IsAlgClosed K]
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) (c : ℕ)
    (hcap : ∀ μ : K, Module.finrank K (Module.End.eigenspace A.toLinearMap μ) ≤ c) :
    Module.finrank K (intertwiningMaps A B) ≤ c * Module.finrank K W := by
  classical
  generalize hdim : Module.finrank K W = d
  induction d using Nat.strong_induction_on generalizing W with
  | h d ih =>
    by_cases hw : Subsingleton W
    · let : Subsingleton W := hw
      let : Subsingleton (intertwiningMaps A B) :=
        ⟨fun f g => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
      have hz : Module.finrank K (intertwiningMaps A B) = 0 := Module.finrank_zero_of_subsingleton
      rw [hz]
      exact Nat.zero_le _
    let : Nontrivial W := not_subsingleton_iff_nontrivial.mp hw
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue B.toLinearMap
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv' : B v = μ • v := hv.apply_eq_smul
    have hv0 : v ≠ 0 := hv.2
    obtain ⟨Bq, hBq⟩ := finrank_intertwiningMaps_le_eigenline_step A B μ v hv0 hv'
    let S := Submodule.span K ({v} : Set W)
    have hSdim : Module.finrank K S = 1 := finrank_span_singleton hv0
    have hquo : Module.finrank K (W ⧸ S) + 1 = d := by
      rw [← hSdim, S.finrank_quotient_add_finrank, hdim]
    have hlt : Module.finrank K (W ⧸ S) < d := by omega
    calc
      _ ≤ Module.finrank K (intertwiningMaps A Bq) +
          Module.finrank K (Module.End.eigenspace A.toLinearMap μ) := hBq
      _ ≤ c * Module.finrank K (W ⧸ S) + c :=
        Nat.add_le_add (ih _ hlt Bq rfl) (hcap μ)
      _ = c * (Module.finrank K (W ⧸ S) + 1) := (Nat.mul_succ _ _).symm
      _ = c * d := congrArg (fun r => c * r) hquo

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_intertwiningMaps_le_of_eigenspace_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_intertwiningMaps_le_of_eigenspace_cap
