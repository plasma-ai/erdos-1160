module

public import Erdos1160.HigmanJordanPrimary
public import Erdos1160.HigmanTensorBlockSum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Erdos1160.Higman

/-- In an ordered collection of Jordan blocks, a row can contribute only at
the matching scalar. If each scalar labels at most `s` blocks, the
swap-fixed eigenspace has dimension at most half of `d*(s+1)`, where `d`
is the sum of the block sizes. -/
theorem two_mul_finrank_symmetricEigenspace_le_jordanBlock_sum
    {K I : Type*} [Field K] [Fintype I] [LinearOrder I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (A : ∀ i, M i ≃ₗ[K] M i) (n : I → ℕ) (a : I → K)
    (u : ∀ i, Module.Basis (Fin (n i + 1)) K (M i))
    (hA : ∀ i (p q : Fin (n i + 1)), (u i).repr (A i (u i q)) p =
      (if p = q then a i else 0) + if q.val = p.val + 1 then 1 else 0)
    (ha : ∀ i, a i ≠ 0) (μ : K) (s : ℕ)
    (hcap : ∀ q : K, Nat.card {j : I // a j = q} ≤ s) :
    2 * Module.finrank K (symmetricEigenspace (LinearEquiv.piCongrRight A) μ) ≤
      (∑ i, (n i + 1)) * (s + 1) := by
  classical
  let : ∀ i, Module.Finite K (M i) := fun i => Module.Finite.of_basis (u i)
  let C (i j : I) := Module.finrank K
    (Module.End.eigenspace (TensorProduct.congr (A i) (A j)).toLinearMap μ)
  let B (i j : I) := if a i * a j = μ then min (n i + 1) (n j + 1) else 0
  let F (i j : I) := if i ≤ j then B i j else 0
  have hBC (i j : I) : C i j ≤ B i j := by
    by_cases h : a i * a j = μ
    · simpa only [B, ite_eq_left h] using
        finrank_jordan_tensor_eigenspace_le_min (A i) (A j) μ (u i) (u j) (a i) (a j) (hA i) (hA j)
    · change Module.finrank K
        (Module.End.eigenspace (TensorProduct.congr (A i) (A j)).toLinearMap μ) ≤ B i j
      rw [TensorProduct.toLinearMap_congr, tensor_eigenspace_eq_bot_of_ne_mul
        (A i).toLinearMap (A j).toLinearMap (a i) (a j) μ
        (isNilpotent_sub_scalar_of_jordanBasis (A i).toLinearMap (u i) (a i) (hA i))
        (isNilpotent_sub_scalar_of_jordanBasis (A j).toLinearMap (u j) (a j) (hA j)) (Ne.symm h)]
      simp only [finrank_bot, Nat.zero_le]
  have htri : Module.finrank K (symmetricEigenspace (LinearEquiv.piCongrRight A) μ) ≤
      ∑ i, ∑ j : {j : I // i ≤ j}, B i j.val :=
    (finrank_symmetricEigenspace_le_block_sum M A μ).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBC i j.val)
  have hF : Module.finrank K (symmetricEigenspace (LinearEquiv.piCongrRight A) μ) ≤
      ∑ i, ∑ j, F i j := by
    simpa only [F, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ] using htri
  have hBsymm (i j : I) : B i j = B j i := by
    simp only [B, mul_comm (a i), min_comm (n i + 1)]
  have hFswap (i j : I) :
      F i j + F j i = B i j + (if i = j then B i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [F, ite_eq_left hij.le, ite_eq_right (not_le_of_gt hij), ite_eq_right hij.ne]
    · simp only [F, le_refl, ite_true]
    · simp only [F, ite_eq_right (not_le_of_gt hji), ite_eq_left hji.le, ite_eq_right hji.ne.symm,
        add_zero, zero_add, hBsymm j i]
  have hdouble :
      2 * (∑ i, ∑ j, F i j) = (∑ i, ∑ j, B i j) + ∑ i, B i i := by
    have hsumSwap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
    calc
      2 * (∑ i, ∑ j, F i j) = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i := by rw [hsumSwap, two_mul]
      _ = ∑ i, ∑ j, (B i j + (if i = j then B i j else 0)) := by
        simp_rw [← Finset.sum_add_distrib, hFswap]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hrow (i : I) : (∑ j, B i j) ≤ (n i + 1) * s := by
    have hs (j : I) : a i * a j = μ ↔ a j = μ / a i := by
      rw [eq_div_iff_mul_eq (ha i), mul_comm]
    calc
      _ ≤ ∑ j : I, if a j = μ / a i then n i + 1 else 0 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        simp only [B, hs]
        split <;> simp only [min_le_left, le_refl]
      _ = (Finset.univ.filter (fun j => a j = μ / a i)).card * (n i + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := by
        rw [Nat.mul_comm]
        apply Nat.mul_le_mul_left
        simpa only [← Fintype.card_eq_nat_card, Fintype.card_subtype] using hcap (μ / a i)
  have hdiag (i : I) : B i i ≤ n i + 1 := by
    dsimp only [B]
    split <;> simp only [min_self, le_refl, Nat.zero_le]
  refine (Nat.mul_le_mul_left 2 hF).trans ?_
  rw [hdouble, Nat.mul_succ, Finset.sum_mul]
  exact Nat.add_le_add (Finset.sum_le_sum fun i _ => hrow i) (Finset.sum_le_sum fun i _ => hdiag i)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.two_mul_finrank_symmetricEigenspace_le_jordanBlock_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.two_mul_finrank_symmetricEigenspace_le_jordanBlock_sum
