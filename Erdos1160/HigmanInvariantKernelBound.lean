module

public import Erdos1160.HigmanLinearStabilizer
public import Erdos1160.HigmanSurjectionFibre
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Finite V] [Finite W]

/-- An automorphism with `c` cyclic generators has at most `|W|^c` preserved
kernels with quotient isomorphic to the finite space `W`. For each preserved
kernel the target coordinate changes count the same number of surjections.
For each target automorphism an intertwining map is determined by its images
on the cyclic generators. -/
theorem card_invariant_quotients_le_card_pow (A : V ≃ₗ[K] V) {c : ℕ} (seeds : Fin c → V)
    (hgen : Submodule.span K (Set.range (fun p : Fin c × ℕ => (A ^ p.2) (seeds p.1))) = ⊤) :
    Nat.card {N : Submodule K V // N.map A.toLinearMap = N ∧ Nonempty ((V ⧸ N) ≃ₗ[K] W)} ≤
      Nat.card W ^ c := by
  classical
  let T := {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker.map A.toLinearMap = f.ker}
  have hdescend (f : T) : ∃ B : W ≃ₗ[K] W, ∀ x, B (f.val x) = f.val (A x) :=
    (exists_linearEquiv_lift_iff f.val f.property.1 A).mpr f.property.2
  choose B hB using hdescend
  let code (f : T) : (W ≃ₗ[K] W) × (Fin c → W) := ⟨B f, fun i => f.val (seeds i)⟩
  have hcode : Function.Injective code := by
    intro f g he
    have hBg : B f = B g := congrArg Prod.fst he
    have hs (i : Fin c) : f.val (seeds i) = g.val (seeds i) := congrFun (congrArg Prod.snd he) i
    apply Subtype.ext
    apply LinearMap.ext_on_range hgen
    rintro ⟨i, n⟩
    induction n with
    | zero => simpa using hs i
    | succ n ih =>
      change f.val ((A ^ (n + 1)) (seeds i)) = g.val ((A ^ (n + 1)) (seeds i))
      simp only [pow_succ', LinearEquiv.mul_apply, ← hB f, ← hB g, ih, hBg]
  let : Finite (W ≃ₗ[K] W) := Finite.of_injective (fun B : W ≃ₗ[K] W => (B : W → W))
    DFunLike.coe_injective
  have hcount := Nat.card_le_card_of_injective code hcode
  change Nat.card {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker.map A.toLinearMap = f.ker} ≤
    Nat.card ((W ≃ₗ[K] W) × (Fin c → W)) at hcount
  rw [card_surjectionsWithInvariantKernel A, Nat.card_prod, Nat.card_fun, Nat.card_fin] at hcount
  rw [Nat.mul_comm (Nat.card (W ≃ₗ[K] W))] at hcount
  exact Nat.le_of_mul_le_mul_right hcount Nat.card_pos

/-- In the binary case with quotient dimension `k`, each of the `c` generators
costs at most `k` bits. -/
theorem card_binary_invariant_quotients_le_pow {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (A : V ≃ₗ[ZMod 2] V) {c : ℕ} (seeds : Fin c → V)
    (hgen : Submodule.span (ZMod 2) (Set.range (fun p : Fin c × ℕ => (A ^ p.2) (seeds p.1))) = ⊤)
    (k : ℕ) :
    Nat.card {N : Submodule (ZMod 2) V // N.map A.toLinearMap = N ∧
      Nonempty ((V ⧸ N) ≃ₗ[ZMod 2] (Fin k → ZMod 2))} ≤ 2 ^ (k * c) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using
    card_invariant_quotients_le_card_pow (W := Fin k → ZMod 2) A seeds hgen

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_binary_invariant_quotients_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binary_invariant_quotients_le_pow
