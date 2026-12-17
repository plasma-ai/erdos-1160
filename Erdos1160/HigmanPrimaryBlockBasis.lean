module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Fin.Rev
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Erdos1160.Higman

/-- Translate a primary quotient so that its root becomes a purely nilpotent variable. -/
noncomputable def primaryBlockTranslate {K : Type*} [Field K] (a : K) (n : ℕ) :
    AdjoinRoot ((X - C a) ^ n) ≃ₐ[K] AdjoinRoot ((X : K[X]) ^ n) :=
  Ideal.quotientEquivAlg _ _ (taylorEquiv a) (by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_sub]
    change Ideal.span {(X : K[X]) ^ n} = Ideal.span {(taylor a X - taylor a (C a)) ^ n}
    simp [taylor_X])

theorem primaryBlockTranslate_root {K : Type*} [Field K] (a : K) (n : ℕ) :
    primaryBlockTranslate a n (AdjoinRoot.root ((X - C a) ^ n)) =
      AdjoinRoot.root ((X : K[X]) ^ n) + algebraMap K _ a := by
  change AdjoinRoot.mk ((X : K[X]) ^ n) (taylor a X) = _
  rw [taylor_X, map_add]
  rfl

/-- The basis of a primary quotient ordered by descending powers of its nilpotent root. -/
noncomputable def primaryBlockBasis {K : Type*} [Field K] (a : K) (n : ℕ) :
    Module.Basis (Fin n) K (AdjoinRoot ((X - C a) ^ n)) :=
  let q := (X : K[X]) ^ n
  let b := (AdjoinRoot.powerBasis' (monic_X.pow n : q.Monic)).basis
  let hn : q.natDegree = n := by simp [q, natDegree_pow]
  ((b.reindex (finCongr hn)).map (primaryBlockTranslate a n).symm.toLinearEquiv).reindex Fin.revPerm

theorem primaryBlockBasis_translate {K : Type*} [Field K] (a : K) (n : ℕ) (i : Fin n) :
    primaryBlockTranslate a n (primaryBlockBasis a n i) =
      AdjoinRoot.root ((X : K[X]) ^ n) ^ i.rev.val := by
  simp only [primaryBlockBasis, Module.Basis.reindex_apply, Module.Basis.map_apply,
    AlgEquiv.coe_toLinearEquiv, AlgEquiv.apply_symm_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Multiplication by the root has the scalar on its diagonal and ones on the superdiagonal. -/
theorem primaryBlockBasis_root_mul {K : Type*} [Field K] (a : K) (d : ℕ) :
    let b := primaryBlockBasis a (d + 1)
    let z := AdjoinRoot.root ((X - C a) ^ (d + 1))
    z * b 0 = a • b 0 ∧ ∀ i : Fin d, z * b i.succ = a • b i.succ + b i.castSucc := by
  let b := primaryBlockBasis a (d + 1)
  let E := primaryBlockTranslate a (d + 1)
  let z := AdjoinRoot.root ((X - C a) ^ (d + 1))
  let x := AdjoinRoot.root ((X : K[X]) ^ (d + 1))
  have hx : x ^ (d + 1) = 0 := by
    rw [show x = AdjoinRoot.mk _ X from rfl, ← map_pow, AdjoinRoot.mk_self]
  have hE : E z = x + algebraMap K _ a := primaryBlockTranslate_root a (d + 1)
  have hb (i : Fin (d + 1)) : E (b i) = x ^ i.rev.val := primaryBlockBasis_translate a (d + 1) i
  change z * b 0 = a • b 0 ∧ ∀ i : Fin d, z * b i.succ = a • b i.succ + b i.castSucc
  constructor
  · apply E.injective
    rw [map_mul, map_smul, hE, hb, Algebra.smul_def, Fin.val_rev_zero]
    change (x + algebraMap K _ a) * x ^ d = algebraMap K _ a * x ^ d
    rw [add_mul, ← pow_succ', hx, zero_add]
  · intro i
    apply E.injective
    rw [map_mul, map_add, map_smul, hE, hb, hb, Algebra.smul_def, add_mul, ← pow_succ']
    have hpow : i.succ.rev.val + 1 = i.castSucc.rev.val := by
      simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hpow]
    exact add_comm _ _

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.primaryBlockBasis_root_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.primaryBlockBasis_root_mul
