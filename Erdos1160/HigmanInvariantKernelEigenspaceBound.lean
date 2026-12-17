module

public import Erdos1160.HigmanInvariantKernelBound
public import Erdos1160.HigmanIntertwinerEigenspaceCap
import Mathlib.FieldTheory.Finiteness

@[expose] public section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Erdos1160.Higman

variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

set_option maxHeartbeats 1000000 in
/-- Scalar extension cannot decrease the dimension of the intertwiner space. -/
theorem finrank_intertwiningMaps_le_baseChange [Module.Finite K V] [Module.Finite K W]
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) :
    Module.finrank K (intertwiningMaps A B) ≤ Module.finrank L
      (intertwiningMaps (A.baseChange K L V V) (B.baseChange K L W W)) := by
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
  exact hd

variable [Finite K] [Finite V] [Finite W]

set_option maxHeartbeats 600000 in
/-- An eigenspace dimension cap after extension to an algebraically closed
field bounds the count of preserved quotients over the original field. -/
theorem card_invariant_quotients_le_pow_of_eigenspace_cap [IsAlgClosed L] (A : V ≃ₗ[K] V) {c : ℕ}
    (hcap : ∀ μ : L, Module.finrank L
      (Module.End.eigenspace (A.baseChange K L V V).toLinearMap μ) ≤ c) :
    Nat.card {N : Submodule K V // N.map A.toLinearMap = N ∧ Nonempty ((V ⧸ N) ≃ₗ[K] W)} ≤
      Nat.card K ^ (c * Module.finrank K W) := by
  classical
  let T := {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker.map A.toLinearMap = f.ker}
  have hdescend (f : T) : ∃ B : W ≃ₗ[K] W, ∀ x, B (f.val x) = f.val (A x) :=
    (exists_linearEquiv_lift_iff f.val f.property.1 A).mpr f.property.2
  choose B hB using hdescend
  let code (f : T) : Σ g : W ≃ₗ[K] W, intertwiningMaps A g := ⟨B f, ⟨f.val, hB f⟩⟩
  have hcode : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    exact congrArg (fun z => z.2.val) he
  let : Finite (W ≃ₗ[K] W) := Finite.of_injective (fun g : W ≃ₗ[K] W => (g : W → W))
    DFunLike.coe_injective
  let : Fintype (W ≃ₗ[K] W) := Fintype.ofFinite (W ≃ₗ[K] W)
  let : Finite (V →ₗ[K] W) := Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W))
    DFunLike.coe_injective
  have hcount := Nat.card_le_card_of_injective code hcode
  change Nat.card {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker.map A.toLinearMap = f.ker} ≤
    Nat.card (Σ g : W ≃ₗ[K] W, intertwiningMaps A g) at hcount
  rw [card_surjectionsWithInvariantKernel A, Nat.card_sigma] at hcount
  have hBcount (g : W ≃ₗ[K] W) :
      Nat.card (intertwiningMaps A g) ≤ Nat.card K ^ (c * Module.finrank K W) := by
    let : Module.Finite L (L ⊗[K] V) := Module.Finite.base_change K L V
    let : Module.Finite L (L ⊗[K] W) := Module.Finite.base_change K L W
    rw [Module.natCard_eq_pow_finrank (K := K)]
    apply Nat.pow_le_pow_right Nat.card_pos
    exact (finrank_intertwiningMaps_le_baseChange (L := L) A g).trans
      (by
        simpa only [Module.finrank_baseChange] using
          finrank_intertwiningMaps_le_of_eigenspace_cap (A.baseChange K L V V)
            (g.baseChange K L W W) c hcap)
  have hsum : (∑ g : W ≃ₗ[K] W, Nat.card (intertwiningMaps A g)) ≤
      Nat.card K ^ (c * Module.finrank K W) * Nat.card (W ≃ₗ[K] W) := by
    calc
      _ ≤ ∑ _ : W ≃ₗ[K] W, Nat.card K ^ (c * Module.finrank K W) :=
        Finset.sum_le_sum (fun g _ => hBcount g)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]
        apply Nat.mul_comm
  exact Nat.le_of_mul_le_mul_right (hcount.trans hsum) Nat.card_pos

/-- For binary quotients of dimension `k`, an eigenspace dimension cap of
`c` over an algebraic closure gives at most `2^(k*c)` preserved kernels. -/
theorem card_binary_invariant_quotients_le_pow_of_eigenspace_cap {E X : Type*}
    [Field E] [Algebra (ZMod 2) E] [IsAlgClosed E] [AddCommGroup X] [Module (ZMod 2) X] [Finite X]
    (A : X ≃ₗ[ZMod 2] X) {c : ℕ} (hcap : ∀ μ : E, Module.finrank E
      (Module.End.eigenspace (A.baseChange (ZMod 2) E X X).toLinearMap μ) ≤ c) (k : ℕ) :
    Nat.card {N : Submodule (ZMod 2) X // N.map A.toLinearMap = N ∧
      Nonempty ((X ⧸ N) ≃ₗ[ZMod 2] (Fin k → ZMod 2))} ≤ 2 ^ (k * c) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.card_zmod, Module.finrank_pi, Fintype.card_fin, Nat.mul_comm c k] using
    card_invariant_quotients_le_pow_of_eigenspace_cap (W := Fin k → ZMod 2) A hcap

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_binary_invariant_quotients_le_pow_of_eigenspace_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binary_invariant_quotients_le_pow_of_eigenspace_cap
