module

public import Erdos1160.ProjectiveLinearTwoSylowLine
public import Erdos1160.ProjectiveSpecialLinearAffineActions
public import Erdos1160.ProjectiveMarkedPairCoordinates

/-!
# The inner torus and the automorphism action on the Sylow line
-/

@[expose] public section

open Matrix Equiv MulAction Subgroup
open scoped MatrixGroups LinearAlgebra.Projectivization OnePoint Pointwise

namespace Erdos1160

private theorem inner_sylow_perm {G : Type*} [Group G] {p : ℕ} (g : G) :
    toPermHom G (Sylow p G) g = toPermHom (MulAut G) (Sylow p G) (MulAut.conj g) := by
  apply Equiv.ext
  intro P
  exact Sylow.smul_def

private theorem faithful_sylow_aut_of_faithful_inner {G : Type*} [Group G] {p : ℕ}
    (hf : Function.Injective (toPermHom G (Sylow p G))) :
    Function.Injective (toPermHom (MulAut G) (Sylow p G)) := by
  let f := toPermHom (MulAut G) (Sylow p G)
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply bot_unique
  intro a ha
  have he : f a = 1 := MonoidHom.mem_ker.mp ha
  change a = 1
  ext x
  apply hf
  rw [inner_sylow_perm, inner_sylow_perm]
  change f (MulAut.conj (a x)) = f (MulAut.conj x)
  have hc : a * MulAut.conj x * a⁻¹ = MulAut.conj (a x) := by
    ext y
    simp [MulAut.conj_apply]
  rw [← hc, map_mul, map_mul, map_inv, he]
  simp

/-- The Sylow line transports all automorphisms to permutations of the
projective line. The inner transformations fixing zero and infinity
induce precisely the square scalars on its remaining points. -/
theorem projective_linear_two_mul_outer_le_torus_normalizer
    (F : Type*) [Field F] [Finite F] {p f : ℕ} [Fact p.Prime] (hf : 0 < f)
    (hq : Nat.card F = p ^ f) (h4 : 4 ≤ Nat.card F)
    (t : Fˣ) (ht : Function.Surjective (fun j : ℤ => t ^ j)) {m : ℕ}
    (hsize : m * ((Nat.card F + 1) * Nat.card F) ≤ Nat.card PSL(2, F)) :
    m * Nat.card (OuterAutomorphismGroup PSL(2, F)) ≤
      Nat.card (normalizer (zpowers (toPermHom Fˣ Fˣ (t ^ 2)) : Set (Perm Fˣ))) := by
  classical
  let G := PSL(2, F)
  let U := projectiveLinearTwoEquivSylowOfFieldOrder F hf hq h4
  have hU (g : G) (x : ℙ F (Fin 2 → F)) : U (g • x) = g • U x :=
    projectiveLinearTwoEquivSylowOfFieldOrder_smul F hf hq h4 g x
  have hi : Function.Injective (toPermHom G (Sylow p G)) := by
    intro a b h
    apply eq_of_smul_eq_smul (α := ℙ F (Fin 2 → F))
    intro x
    apply U.injective
    rw [hU, hU]
    exact DFunLike.congr_fun h (U x)
  have hconj : Function.Injective (MulAut.conj (G := G)) :=
    fun a b h => hi (by rw [inner_sylow_perm, inner_sylow_perm, h])
  let E := (OnePoint.equivProjectivization F).trans U
  let : MulAction (MulAut G) (OnePoint F) := E.mulAction _
  have hE (a : MulAut G) (x : OnePoint F) : E (a • x) = a • E x := E.apply_symm_apply _
  let : FaithfulSMul (MulAut G) (OnePoint F) := ⟨fun {a b} h => by
    apply faithful_sylow_aut_of_faithful_inner hi
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    exact ((hE a x).symm.trans (congrArg E (h x))).trans (hE b x)⟩
  have hlift (A : SL(2, F)) (x : OnePoint F) :
      MulAut.conj (A : G) • x = (A : GL (Fin 2) F) • x := by
    apply E.injective
    rw [hE]
    change (A : G) • U (OnePoint.equivProjectivization F x) =
      U (OnePoint.equivProjectivization F ((A : GL (Fin 2) F) • x))
    rw [← hU, OnePoint.equivProjectivization_smul, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    apply congrArg U
    generalize OnePoint.equivProjectivization F x = D
    induction D using Projectivization.ind with | _ v hv => rfl
  refine mul_card_outer_le_of_square_affine_action t ht ?_ hconj ?_ ?_
  · have hc : Nat.card (OnePoint F) = Nat.card F + 1 := Finite.card_option
    simpa only [hc, Nat.add_sub_cancel] using hsize
  · intro g hinf hzero
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    rw [hlift] at hinf hzero
    obtain ⟨b, hb⟩ := affine_action_eq_square_of_fix_infinity_zero (A : GL (Fin 2) F)
      A.det_coe hinf hzero
    exact ⟨b, fun x => (hlift A x).trans (hb x)⟩
  · obtain ⟨A, hA, ha⟩ := square_scalar_special_linear_affine_action t
    exact ⟨(A : G), (hlift A ∞).trans hA, fun x => (hlift A x).trans (ha x)⟩

end Erdos1160
