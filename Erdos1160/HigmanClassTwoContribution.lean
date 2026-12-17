module

public import Erdos1160.HigmanQuadraticKernelEstimate
public import Erdos1160.HigmanFixedSpaceStabilizer
public import Erdos1160.HigmanGaussianProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- Ignore invariance and count all quotient kernels of the given dimension. -/
theorem card_invariantQuadraticKernel_le_gauss (d k : ℕ) (A : AddAut (Fin d → ZMod 2)) :
    Nat.card (InvariantQuadraticKernel d k A) ≤ gaussCard (d * (d + 1) / 2) k := by
  let V := Idx d → ZMod 2
  let V' := Module.Dual (ZMod 2) V
  let e (N : InvariantQuadraticKernel d k A) : DimSubspace V' k :=
    ⟨N.val.dualAnnihilator, by
      rw [← (Subspace.quotEquivAnnihilator N.val).finrank_eq, N.property.2.some.finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩
  let : Finite V' := Finite.of_injective (fun f : V' => (f : V → ZMod 2)) DFunLike.coe_injective
  let : Finite (Submodule (ZMod 2) V') := Finite.of_injective
    (fun N : Submodule (ZMod 2) V' => (N : Set V')) SetLike.coe_injective
  have he : Function.Injective e := fun _ _ h => Subtype.ext
    (Subspace.dualAnnihilator_inj.mp (congrArg (fun S : DimSubspace V' k => S.val) h))
  have hD : Module.finrank (ZMod 2) V' = d * (d + 1) / 2 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, card_idx]
  have h := Nat.card_le_card_of_injective e he
  rwa [card_dimSubspace_eq_gaussCard, hD] at h

/-- The bound for a single summand of the class count, before division by the source group. -/
noncomputable def quadraticKernelSumBound (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  gaussCard D k + ∑ f : Fin d,
    min (glCard d) (gaussCard d f * (2 ^ (f * (d - f)) * glCard (d - f))) *
      min (gaussCard D k) (quadraticNonidentityKernelBound d k f)

private theorem finrank_fixed_lt_of_ne_identity (d : ℕ) (A : AddAut (Fin d → ZMod 2))
    (hA : A ≠ AddEquiv.refl _) :
    Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker < d := by
  let T := A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id
  have h := T.ker.finrank_le
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  apply lt_of_le_of_ne h
  intro hdim
  have htop : T.ker = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hdim)
  have hz := LinearMap.ker_eq_top.mp htop
  apply hA
  apply AddEquiv.ext
  intro v
  exact sub_eq_zero.mp (LinearMap.congr_fun hz v)

/-- Bound the Burnside numerator by grouping nonidentity automorphisms by fixed-space dimension. -/
theorem quadraticInvariantKernelSum_le_split_bound (d k : ℕ) :
    quadraticInvariantKernelSum d k ≤ quadraticKernelSumBound d k := by
  classical
  let V := Fin d → ZMod 2
  let G := AddAut V
  let identity : G := AddEquiv.refl V
  let G' := {A : G // A ≠ identity}
  let S (A : G) := Nat.card (InvariantQuadraticKernel d k A)
  let f (A : G') : Fin d :=
    ⟨Module.finrank (ZMod 2) (A.val.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker,
      finrank_fixed_lt_of_ne_identity d A.val A.property⟩
  let B (j : Fin d) := min (gaussCard (d * (d + 1) / 2) k) (quadraticNonidentityKernelBound d k j)
  let : Finite G := finite_addAut d
  let : Fintype G := Fintype.ofFinite G
  have hpoint (A : G') : S A.val ≤ B (f A) := le_min
    (card_invariantQuadraticKernel_le_gauss d k A.val)
    (card_invariantQuadraticKernel_le_nonidentity_bound d k A.val A.property)
  have hcount (j : Fin d) : Nat.card {A : G' // f A = j} ≤
      min (glCard d) (gaussCard d j * (2 ^ (j * (d - j)) * glCard (d - j))) := by
    let embed : {A : G' // f A = j} → {A : G //
        Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker = j.val} :=
      fun A => ⟨A.val.val, congrArg Fin.val A.property⟩
    have hi : Function.Injective embed := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {A : G //
        Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker = j.val} => z.val) h
    have hfull := Nat.card_le_card_of_injective (fun A : {A : G' // f A = j} => A.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h))
    rw [show Nat.card G = glCard d from card_addAut_eq_glCard d] at hfull
    exact le_min hfull ((Nat.card_le_card_of_injective embed hi).trans (card_fixedSubspace_finrank_eq_le d j))
  have hsplit : (∑ A : G', S A.val) ≤ ∑ j : Fin d,
      min (glCard d) (gaussCard d j * (2 ^ (j * (d - j)) * glCard (d - j))) * B j := by
    calc
      _ ≤ ∑ A : G', B (f A) := Finset.sum_le_sum fun A _ => hpoint A
      _ = ∑ j : Fin d, Nat.card {A : G' // f A = j} * B j := by
        rw [← Fintype.sum_fiberwise' f B]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card]
      _ ≤ _ := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hcount j)
  change (∑ A : G, S A) ≤ quadraticKernelSumBound d k
  rw [Fintype.sum_eq_add_sum_subtype_ne S identity]
  exact Nat.add_le_add (card_invariantQuadraticKernel_le_gauss d k identity) hsplit

/-- The unconditional class-two count is at most the sum of the bounded Burnside averages. -/
theorem central_elementary_square_count_le_split_bound (n : ℕ) :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ n) ≤
      ∑ d ∈ Finset.range (n + 1), quadraticKernelSumBound d (n - d) / glCard d := by
  rw [central_elementary_square_count_eq_invariantKernelSum]
  exact Finset.sum_le_sum fun d _ => Nat.div_le_div_right (quadraticInvariantKernelSum_le_split_bound d (n - d))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_elementary_square_count_le_split_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_count_le_split_bound
