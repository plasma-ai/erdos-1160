module

public import Erdos1160.HigmanGroup
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Finset

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- Index the coefficients in the first row of an upper triangular family. -/
def idxZero (j : Fin (d + 1)) : Idx (d + 1) :=
  ⟨(0, j), Fin.zero_le j⟩

/-- Include the coefficients involving only the last `d` coordinates. -/
def idxSucc (p : Idx d) : Idx (d + 1) :=
  ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_le_succ_iff.mpr p.2⟩

private noncomputable def idxSplit (d : ℕ) : Fin (d + 1) ⊕ Idx d ≃ Idx (d + 1) :=
  Equiv.ofBijective (Sum.elim idxZero idxSucc) ⟨by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (congrArg (fun p : Idx (d + 1) => p.1.2) h)
      | inr b => exact (Fin.succ_ne_zero b.1.1 (congrArg (fun p : Idx (d + 1) => p.1.1) h).symm).elim
    | inr a =>
      cases b with
      | inl b => exact (Fin.succ_ne_zero a.1.1 (congrArg (fun p : Idx (d + 1) => p.1.1) h)).elim
      | inr b =>
        apply congrArg Sum.inr
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.succ_injective d (congrArg (fun p : Idx (d + 1) => p.1.1) h)
        · exact Fin.succ_injective d (congrArg (fun p : Idx (d + 1) => p.1.2) h), by
    rintro ⟨⟨i, j⟩, hij⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact ⟨Sum.inl j, rfl⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact (not_le_of_gt (Fin.succ_pos i) hij).elim
    · exact ⟨Sum.inr ⟨(i, j), Fin.succ_le_succ_iff.mp hij⟩, rfl⟩⟩

/-- Split the bilinear form into its first row and its restriction to the
remaining coordinates. -/
theorem beta_cons (b : Idx (d + 1) → Fin k → ZMod 2)
    (x y : ZMod 2) (v w : Fin d → ZMod 2) :
    beta b (Fin.cons x v) (Fin.cons y w) =
      (x * y) • b (idxZero 0) + (∑ j : Fin d, (x * w j) • b (idxZero j.succ)) +
        beta (b ∘ idxSucc) v w := by
  classical
  funext l
  let f (p : Idx (d + 1)) := (Fin.cons x v : Fin (d + 1) → ZMod 2) p.1.1 *
    (Fin.cons y w : Fin (d + 1) → ZMod 2) p.1.2 * b p l
  change (∑ p, f p) = _
  rw [← (idxSplit d).sum_comp f, Fintype.sum_sum_type]
  change (∑ j, f (idxZero j)) + (∑ p, f (idxSucc p)) = _
  rw [Fin.sum_univ_succ]
  simp only [f, idxZero, idxSucc, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, beta, Function.comp_apply]

/-- info: 'Erdos1160.Higman.beta_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms beta_cons

end Erdos1160.Higman
