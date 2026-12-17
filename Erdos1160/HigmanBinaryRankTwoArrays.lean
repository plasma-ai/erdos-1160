module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- Interpret the rows of a binary array as the images of the standard basis. -/
noncomputable def binaryArrayLinearMap (A : Fin d → Fin k → ZMod 2) :
    (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  (Pi.basisFun (ZMod 2) (Fin d)).constr (ZMod 2) A

@[simp] theorem binaryArrayLinearMap_apply_single (A : Fin d → Fin k → ZMod 2) (i : Fin d) :
    binaryArrayLinearMap A (Pi.single i 1) = A i := by
  rw [← Pi.basisFun_apply]
  exact (Pi.basisFun (ZMod 2) (Fin d)).constr_basis (ZMod 2) A i

/-- A binary array whose rows span at most two dimensions. -/
def HasBinaryArrayRankAtMostTwo (A : Fin d → Fin k → ZMod 2) : Prop :=
  Module.finrank (ZMod 2) (binaryArrayLinearMap A).range ≤ 2

private theorem exists_binaryRankTwoFactorization {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W) (hf : Module.finrank (ZMod 2) f.range ≤ 2) :
    ∃ (l : V →ₗ[ZMod 2] (Fin 2 → ZMod 2)) (m : (Fin 2 → ZMod 2) →ₗ[ZMod 2] W),
      m.comp l = f := by
  classical
  let r := Module.finrank (ZMod 2) f.range
  let e : f.range ≃ₗ[ZMod 2] (Fin r → ZMod 2) := (Module.finBasis (ZMod 2) f.range).equivFun
  let pad : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun z i => if h : (i : ℕ) < r then z ⟨i, h⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases hi : (i : ℕ) < r <;> simp [hi]
      map_smul' := by
        intro c x
        funext i
        by_cases hi : (i : ℕ) < r <;> simp [hi] }
  let cut : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun z i => z (Fin.castLE hf i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpad (z : Fin r → ZMod 2) : cut (pad z) = z := by
    funext i
    change (if h : (i : ℕ) < r then z ⟨i, h⟩ else 0) = z i
    rw [dite_eq_left i.isLt]
  refine ⟨pad.comp (e.toLinearMap.comp f.rangeRestrict),
    f.range.subtype.comp (e.symm.toLinearMap.comp cut), ?_⟩
  ext v
  change (↑(e.symm (cut (pad (e (f.rangeRestrict v))))) : W) = f v
  rw [hpad, e.symm_apply_apply]
  rfl

/-- Evaluating a rank-at-most-two bilinear pairing on coordinate families gives a rank-at-most-two
binary array. -/
theorem hasBinaryArrayRankAtMostTwo_of_pairing {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (hf : Module.finrank (ZMod 2) f.range ≤ 2)
    (x : Fin d → V) (y : Fin k → W) :
    HasBinaryArrayRankAtMostTwo (fun i j => f (x i) (y j)) := by
  obtain ⟨l, m, hm⟩ := exists_binaryRankTwoFactorization f hf
  let xMap := (Pi.basisFun (ZMod 2) (Fin d)).constr (ZMod 2) x
  let yMap : (W →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun g j => g (y j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hA : binaryArrayLinearMap (fun i j => f (x i) (y j)) =
      (yMap.comp m).comp (l.comp xMap) := by
    apply (Pi.basisFun (ZMod 2) (Fin d)).ext
    intro i
    rw [Pi.basisFun_apply, binaryArrayLinearMap_apply_single]
    have hx : xMap (Pi.single i 1) = x i := by
      rw [← Pi.basisFun_apply]
      exact (Pi.basisFun (ZMod 2) (Fin d)).constr_basis (ZMod 2) x i
    funext j
    change f (x i) (y j) = m (l (xMap (Pi.single i 1))) (y j)
    rw [hx]
    exact congrArg (fun g : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 => g (x i) (y j)) hm.symm
  rw [HasBinaryArrayRankAtMostTwo, hA]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    ((LinearMap.finrank_range_le (yMap.comp m)).trans_eq (Module.finrank_fin_fun _))

/-- Choose a two-dimensional factorization for each array and count its two factors by their
values on the standard bases. -/
theorem card_binaryRankAtMostTwoArray_le (d k : ℕ) :
    Nat.card {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A} ≤
      2 ^ (2 * (d + k)) := by
  classical
  let X := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A}
  choose l m hm using fun A : X => exists_binaryRankTwoFactorization
    (binaryArrayLinearMap A.val) A.property
  let code (A : X) : (Fin d → Fin 2 → ZMod 2) × (Fin 2 → Fin k → ZMod 2) :=
    (fun i => l A (Pi.single i 1), fun j => m A (Pi.single j 1))
  have hcode : Function.Injective code := by
    intro A B h
    have hl : l A = l B := by
      apply (Pi.basisFun (ZMod 2) (Fin d)).ext
      intro i
      rw [Pi.basisFun_apply]
      exact congrArg (fun c => c.1 i) h
    have hM : m A = m B := by
      apply (Pi.basisFun (ZMod 2) (Fin 2)).ext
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
    Nat.card X ≤ Nat.card ((Fin d → Fin 2 → ZMod 2) × (Fin 2 → Fin k → ZMod 2)) :=
      Nat.card_le_card_of_injective code hcode
    _ = 2 ^ (2 * (d + k)) := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul,
        ← pow_add, Nat.mul_add, Nat.mul_comm k 2]

end Erdos1160.Higman
