module

public import Erdos1160.HigmanJordanDualCyclic
public import Erdos1160.HigmanTensorPrimary

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Removing the scalar from a Jordan block leaves the backwards shift,
which vanishes after a number of applications equal to the block size. -/
theorem isNilpotent_sub_scalar_of_jordanBasis {d : ℕ} (A : Module.End K V)
    (u : Module.Basis (Fin (d + 1)) K V) (a : K)
    (hA : ∀ i j : Fin (d + 1), u.repr (A (u j)) i =
      (if i = j then a else 0) + if j.val = i.val + 1 then 1 else 0) :
    IsNilpotent (A - a • 1) := by
  let N := A - a • 1
  have hcoord (i j : Fin (d + 1)) :
      u.repr (N (u j)) i = if j.val = i.val + 1 then 1 else 0 := by
    simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hA, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [eq_comm (a := j), add_sub_cancel_left]
  have hz : N (u 0) = 0 := by
    apply u.repr.injective
    ext i
    simp [hcoord]
  have hs (j : Fin d) : N (u j.succ) = u j.castSucc := by
    apply u.repr.injective
    ext i
    rw [hcoord]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    have hi : j.succ.val = i.val + 1 ↔ j.castSucc = i := by
      rw [Fin.ext_iff]
      simp
    simp only [hi]
  have hpow (n : ℕ) (j : Fin (d + 1)) (hj : j.val < n) : (N ^ n) (u j) = 0 := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      induction j using Fin.cases with
      | zero => rw [hz, map_zero]
      | succ j =>
        rw [hs]
        exact ih _ (by simpa using hj)
  change IsNilpotent N
  refine ⟨d + 1, u.ext ?_⟩
  intro j
  rw [LinearMap.zero_apply]
  exact hpow _ _ j.isLt

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.isNilpotent_sub_scalar_of_jordanBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.isNilpotent_sub_scalar_of_jordanBasis
