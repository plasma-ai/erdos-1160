module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block diagonal embeddings of general linear groups

Two invertible matrices give an invertible block diagonal matrix. An
identity block embeds the group of smaller matrices into the larger group.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace Erdos1160

variable (R : Type*) [CommSemiring R]
variable (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Put two invertible matrices on the diagonal of a matrix indexed by a sum. -/
def sumBlockDiagonalGeneralLinearGroup : GL m R × GL n R →* GL (m ⊕ n) R :=
  let diagonal : Matrix m m R × Matrix n n R →* Matrix (m ⊕ n) (m ⊕ n) R :=
    { toFun := fun A => fromBlocks A.1 0 0 A.2
      map_one' := by simp [fromBlocks_one]
      map_mul' := fun A B => by
        change fromBlocks (A.1 * B.1) 0 0 (A.2 * B.2) =
          fromBlocks A.1 0 0 A.2 * fromBlocks B.1 0 0 B.2
        rw [fromBlocks_multiply]
        simp }
  (Units.map diagonal).comp
    (MulEquiv.prodUnits (M := Matrix m m R) (N := Matrix n n R)).symm.toMonoidHom

@[simp]
theorem coe_sumBlockDiagonalGeneralLinearGroup (A : GL m R) (B : GL n R) :
    (sumBlockDiagonalGeneralLinearGroup R m n (A, B) : Matrix (m ⊕ n) (m ⊕ n) R) =
      fromBlocks (A : Matrix m m R) 0 0 (B : Matrix n n R) :=
  rfl

theorem sumBlockDiagonalGeneralLinearGroup_injective :
    Function.Injective (sumBlockDiagonalGeneralLinearGroup R m n) := by
  rintro ⟨A, B⟩ ⟨C, D⟩ h
  apply Prod.ext <;> apply Units.ext
  · simpa using congrArg (fun U : GL (m ⊕ n) R => toBlocks₁₁ (U : Matrix (m ⊕ n) (m ⊕ n) R)) h
  · simpa using congrArg (fun U : GL (m ⊕ n) R => toBlocks₂₂ (U : Matrix (m ⊕ n) (m ⊕ n) R)) h

variable {m n}

/-- Reindex the general linear group along an equivalence of index types. -/
def generalLinearGroupReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexAlgEquiv R R e).toMulEquiv

/-- Embed a product of general linear groups by block diagonals. -/
def blockDiagonalGeneralLinearGroup (a b : ℕ) :
    GL (Fin a) R × GL (Fin b) R →* GL (Fin (a + b)) R :=
  (generalLinearGroupReindex R finSumFinEquiv).toMonoidHom.comp
    (sumBlockDiagonalGeneralLinearGroup R (Fin a) (Fin b))

theorem blockDiagonalGeneralLinearGroup_injective (a b : ℕ) :
    Function.Injective (blockDiagonalGeneralLinearGroup R a b) :=
  (generalLinearGroupReindex R (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).injective.comp
    (sumBlockDiagonalGeneralLinearGroup_injective R (Fin a) (Fin b))

/-- The general linear group in dimension one is the group of scalars. -/
def generalLinearGroupFinOneEquiv : GL (Fin 1) R ≃* Rˣ :=
  Units.mapEquiv (uniqueRingEquiv (m := Fin 1) (A := R)).toMulEquiv

/-- Append an invertible scalar block to an invertible matrix. -/
def scalarBlockGeneralLinearGroup (a : ℕ) : GL (Fin a) R × Rˣ →* GL (Fin (a + 1)) R :=
  (blockDiagonalGeneralLinearGroup R a 1).comp
    ((MulEquiv.refl (GL (Fin a) R)).prodCongr (generalLinearGroupFinOneEquiv R).symm).toMonoidHom

theorem scalarBlockGeneralLinearGroup_injective (a : ℕ) :
    Function.Injective (scalarBlockGeneralLinearGroup R a) :=
  (blockDiagonalGeneralLinearGroup_injective R a 1).comp
    ((MulEquiv.refl (GL (Fin a) R)).prodCongr (generalLinearGroupFinOneEquiv R).symm).injective

/-- Embed the general linear group into a group of at least the same dimension. -/
def generalLinearGroupEmbed {a b : ℕ} (h : a ≤ b) : GL (Fin a) R →* GL (Fin b) R :=
  (generalLinearGroupReindex R (finCongr (Nat.add_sub_of_le h))).toMonoidHom.comp
    ((blockDiagonalGeneralLinearGroup R a (b - a)).comp
      (MonoidHom.inl (GL (Fin a) R) (GL (Fin (b - a)) R)))

theorem generalLinearGroupEmbed_injective {a b : ℕ} (h : a ≤ b) :
    Function.Injective (generalLinearGroupEmbed R h) :=
  (generalLinearGroupReindex R (finCongr (Nat.add_sub_of_le h))).injective.comp
    ((blockDiagonalGeneralLinearGroup_injective R a (b - a)).comp
      (fun _ _ he => congrArg Prod.fst he))

/-- An injective homomorphism bounds the number of square roots of the identity
in a Sylow subgroup by the corresponding count in the target. -/
theorem card_sylow_sq_eq_one_le_of_injective {G H : Type*} [Group G] [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] (f : G →* H) (hf : Function.Injective f)
    (P : Sylow p G) (Q : Sylow p H) :
    Nat.card {x : P // x ^ 2 = 1} ≤ Nat.card {x : Q // x ^ 2 = 1} := by
  obtain ⟨S, hS⟩ := (P.isPGroup'.map f).exists_le_sylow
  let g : P →* Q := (S.equiv Q).toMonoidHom.comp
    ((Subgroup.inclusion hS).comp (f.subgroupMap (P : Subgroup G)))
  have hg : Function.Injective g :=
    (S.equiv Q).injective.comp ((Subgroup.inclusion_injective hS).comp (f.subgroupMap_injective _ hf))
  let t (x : {x : P // x ^ 2 = 1}) : {y : Q // y ^ 2 = 1} :=
    ⟨g x.1, by rw [← map_pow, x.2, map_one]⟩
  exact Nat.card_le_card_of_injective t (fun _ _ he => Subtype.ext (hg (congrArg Subtype.val he)))

/-- info: 'Erdos1160.scalarBlockGeneralLinearGroup_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalarBlockGeneralLinearGroup_injective

/-- info: 'Erdos1160.generalLinearGroupEmbed_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalLinearGroupEmbed_injective

/-- info: 'Erdos1160.card_sylow_sq_eq_one_le_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_sq_eq_one_le_of_injective

end Erdos1160
