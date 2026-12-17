module

public import Erdos1160.HigmanPrimaryCyclicDecomposition

@[expose] public section

set_option autoImplicit false

open Polynomial Submodule
open scoped DirectSum

namespace Erdos1160.Higman

universe u v

/-- Omit the zero summands and express the primary decomposition as a finite product. -/
theorem exists_positive_primaryCyclic_decomposition {K : Type u} [Field K] [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A : V →ₗ[K] V) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → K) (n : ι → ℕ),
      Nonempty (Module.AEval' A ≃ₗ[K[X]] ∀ i : ι, K[X] ⧸ K[X] ∙ (X - C (a i)) ^ (n i + 1)) := by
  classical
  obtain ⟨ι, hι, a, e, ⟨E⟩⟩ := exists_primaryCyclic_decomposition A
  let W (i : ι) := K[X] ⧸ K[X] ∙ (X - C (a i)) ^ e i
  let J := {i : ι // 0 < e i}
  let n (j : J) := e j.val - 1
  have hzero (i : ι) (hi : ¬ 0 < e i) (x : W i) : 0 = x := by
    have hs : (K[X] ∙ (X - C (a i)) ^ e i) = ⊤ := by
      rw [Nat.eq_zero_of_not_pos hi, pow_zero]
      exact Ideal.span_singleton_one
    let S := Submodule.quotEquivOfEq _ _ hs
    exact S.injective (Subsingleton.elim _ _)
  let E₁ : (∀ i, W i) ≃ₗ[K[X]] ∀ j : J, W j.val :=
    { toFun := fun x j => x j.val
      invFun := fun x i => if hi : 0 < e i then x ⟨i, hi⟩ else 0
      left_inv := by
        intro x
        funext i
        dsimp only
        split
        · rfl
        · exact hzero i ‹_› (x i)
      right_inv := by
        intro x
        funext j
        exact dite_eq_left j.property
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hspan (j : J) :
      (K[X] ∙ (X - C (a j.val)) ^ e j.val) = (K[X] ∙ (X - C (a j.val)) ^ (n j + 1)) := by
    have hn : n j + 1 = e j.val := Nat.sub_add_cancel j.property
    rw [hn]
  let E₂ := LinearEquiv.piCongrRight (fun j : J => Submodule.quotEquivOfEq _ _ (hspan j))
  exact ⟨J, Fintype.ofFinite J, a ∘ Subtype.val, n,
    ⟨E.trans ((DirectSum.linearEquivFunOnFintype K[X] ι W).trans (E₁.trans E₂))⟩⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_positive_primaryCyclic_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_positive_primaryCyclic_decomposition
