module

public import Erdos1160.HigmanBinaryRankTwoArrays
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- A binary array whose rows span at most `r` dimensions. -/
def HasBinaryArrayRankAtMost (r : ℕ) (A : Fin d → Fin k → ZMod 2) : Prop :=
  Module.finrank (ZMod 2) (binaryArrayLinearMap A).range ≤ r

private theorem exists_binaryRankFactorization {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (r : ℕ)
    (f : V →ₗ[ZMod 2] W) (hf : Module.finrank (ZMod 2) f.range ≤ r) :
    ∃ (l : V →ₗ[ZMod 2] (Fin r → ZMod 2)) (m : (Fin r → ZMod 2) →ₗ[ZMod 2] W),
      m.comp l = f := by
  classical
  let s := Module.finrank (ZMod 2) f.range
  let e : f.range ≃ₗ[ZMod 2] (Fin s → ZMod 2) := (Module.finBasis (ZMod 2) f.range).equivFun
  let pad : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun z i => if h : (i : ℕ) < s then z ⟨i, h⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases hi : (i : ℕ) < s <;> simp [hi]
      map_smul' := by
        intro c x
        funext i
        by_cases hi : (i : ℕ) < s <;> simp [hi] }
  let cut : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) :=
    { toFun := fun z i => z (Fin.castLE hf i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpad (z : Fin s → ZMod 2) : cut (pad z) = z := by
    funext i
    change (if h : (i : ℕ) < s then z ⟨i, h⟩ else 0) = z i
    rw [dite_eq_left i.isLt]
  refine ⟨pad.comp (e.toLinearMap.comp f.rangeRestrict),
    f.range.subtype.comp (e.symm.toLinearMap.comp cut), ?_⟩
  ext v
  change (↑(e.symm (cut (pad (e (f.rangeRestrict v))))) : W) = f v
  rw [hpad, e.symm_apply_apply]
  rfl

/-- Evaluating a binary bilinear pairing on coordinate families does not increase its rank. -/
theorem hasBinaryArrayRankAtMost_of_pairing {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (r : ℕ)
    (f : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (hf : Module.finrank (ZMod 2) f.range ≤ r)
    (x : Fin d → V) (y : Fin k → W) :
    HasBinaryArrayRankAtMost r (fun i j => f (x i) (y j)) := by
  let b := Pi.basisFun (ZMod 2) (Fin d)
  let xMap := b.constr (ZMod 2) x
  let yMap : (W →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun g j => g (y j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let out := yMap.comp f.range.subtype
  have hA : binaryArrayLinearMap (fun i j => f (x i) (y j)) =
      out.comp (f.rangeRestrict.comp xMap) := by
    apply b.ext
    intro i
    have hx : xMap (b i) = x i := b.constr_basis (ZMod 2) x i
    have hb : b i = Pi.single i 1 := Pi.basisFun_apply (ZMod 2) (Fin d) i
    rw [hb, binaryArrayLinearMap_apply_single]
    funext j
    change f (x i) (y j) = f (xMap (Pi.single i 1)) (y j)
    rw [← hb, hx]
  rw [HasBinaryArrayRankAtMost, hA]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    ((LinearMap.finrank_range_le out).trans hf)

/-- Count binary arrays by the two factors of a chosen factorization through `r` dimensions. -/
theorem card_binaryRankBoundedArray_le (r d k : ℕ) :
    Nat.card {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A} ≤
      2 ^ (r * (d + k)) := by
  classical
  let X := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A}
  choose l m hm using fun A : X => exists_binaryRankFactorization r
    (binaryArrayLinearMap A.val) A.property
  let code (A : X) : (Fin d → Fin r → ZMod 2) × (Fin r → Fin k → ZMod 2) :=
    (fun i => l A (Pi.single i 1), fun j => m A (Pi.single j 1))
  have hcode : Function.Injective code := by
    intro A B h
    have hl : l A = l B := by
      apply (Pi.basisFun (ZMod 2) (Fin d)).ext
      intro i
      rw [Pi.basisFun_apply]
      exact congrArg (fun c => c.1 i) h
    have hM : m A = m B := by
      apply (Pi.basisFun (ZMod 2) (Fin r)).ext
      intro j
      rw [Pi.basisFun_apply]
      exact congrArg (fun c => c.2 j) h
    have he : binaryArrayLinearMap A.val = binaryArrayLinearMap B.val := by
      rw [← hm A, ← hm B, hl, hM]
    apply Subtype.ext
    funext i
    simpa only [binaryArrayLinearMap_apply_single] using
      congrArg (fun f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) =>
        f (Pi.single i 1)) he
  calc
    Nat.card X ≤ Nat.card ((Fin d → Fin r → ZMod 2) × (Fin r → Fin k → ZMod 2)) :=
      Nat.card_le_card_of_injective code hcode
    _ = 2 ^ (r * (d + k)) := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul,
        ← pow_add, Nat.mul_add, Nat.mul_comm k r]

end Erdos1160.Higman
