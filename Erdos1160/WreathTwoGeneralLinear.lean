module

public import Erdos1160.GeneralLinearGroupBlockDiagonal
public import Erdos1160.WreathTwo
import Mathlib.Data.Matrix.Block

/-!
# Block embeddings of wreath products in general linear groups

Two copies of a linear subgroup act on equal diagonal blocks. The
nonidentity element of the cyclic group of order two exchanges the blocks.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Erdos1160

variable (R : Type*) [CommSemiring R] (n : ℕ)

private abbrev Block := Fin n ⊕ Fin n

private def blockSwapMatrix : Matrix (Block n) (Block n) R :=
  fromBlocks (0 : Matrix (Fin n) (Fin n) R) 1 1 0

private theorem blockSwapMatrix_mul_self :
    blockSwapMatrix R n * blockSwapMatrix R n = 1 := by
  simp [blockSwapMatrix, fromBlocks_multiply]

private def blockSwapUnit : GL (Block n) R :=
  ⟨blockSwapMatrix R n, blockSwapMatrix R n,
    blockSwapMatrix_mul_self R n, blockSwapMatrix_mul_self R n⟩

private theorem blockSwapUnit_mul_self : blockSwapUnit R n * blockSwapUnit R n = 1 :=
  Units.ext (blockSwapMatrix_mul_self R n)

private def blockSwapHom : WreathTwoC2 →* GL (Block n) R where
  toFun c := if c = 1 then 1 else blockSwapUnit R n
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    rcases wreathTwo_c2_cases a with rfl | rfl <;>
      rcases wreathTwo_c2_cases b with rfl | rfl <;>
      simp [wreathTwoSwap_ne_one, blockSwapUnit_mul_self]

private theorem blockSwapHom_swap : blockSwapHom R n wreathTwoSwap = blockSwapUnit R n := by
  change (if wreathTwoSwap = 1 then (1 : GL (Block n) R) else blockSwapUnit R n) = _
  exact ite_eq_right wreathTwoSwap_ne_one

variable (S : Subgroup (GL (Fin n) R))

private def wreathDiagonal : S × S →* GL (Block n) R :=
  (sumBlockDiagonalGeneralLinearGroup R (Fin n) (Fin n)).comp (S.subtype.prodMap S.subtype)

private theorem wreathDiagonal_val (x : S × S) :
    (wreathDiagonal R n S x).val = fromBlocks x.1.val.val 0 0 x.2.val.val :=
  rfl

private def wreathTwoBlockHom : WreathTwo S →* GL (Block n) R :=
  SemidirectProduct.lift (wreathDiagonal R n S) (blockSwapHom R n) (by
    intro c
    apply MonoidHom.ext
    intro x
    rcases wreathTwo_c2_cases c with rfl | rfl
    · simp
    · apply Units.ext
      change (wreathDiagonal R n S (wreathSwapAction S wreathTwoSwap x)).val =
        (blockSwapHom R n wreathTwoSwap * wreathDiagonal R n S x *
          (blockSwapHom R n wreathTwoSwap)⁻¹).val
      rw [wreathSwapAction_swap, blockSwapHom_swap]
      change fromBlocks x.2.val.val 0 0 x.1.val.val =
        blockSwapMatrix R n * fromBlocks x.1.val.val 0 0 x.2.val.val * blockSwapMatrix R n
      simp [blockSwapMatrix, fromBlocks_multiply])

private theorem wreathTwoBlockHom_val_one (x : S × S) :
    (wreathTwoBlockHom R n S ⟨x, 1⟩).val = fromBlocks x.1.val.val 0 0 x.2.val.val := by
  change (wreathDiagonal R n S x * blockSwapHom R n 1).val = _
  rw [map_one, mul_one, wreathDiagonal_val]

private theorem wreathTwoBlockHom_val_swap (x : S × S) :
    (wreathTwoBlockHom R n S ⟨x, wreathTwoSwap⟩).val = fromBlocks 0 x.1.val.val x.2.val.val 0 := by
  change (wreathDiagonal R n S x * blockSwapHom R n wreathTwoSwap).val = _
  rw [blockSwapHom_swap]
  change fromBlocks x.1.val.val 0 0 x.2.val.val * blockSwapMatrix R n = _
  simp [blockSwapMatrix, fromBlocks_multiply]

private theorem wreathTwoBlockHom_injective [Nontrivial R] (hn : 0 < n) :
    Function.Injective (wreathTwoBlockHom R n S) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rintro ⟨⟨a, b⟩, x⟩ ⟨⟨c, d⟩, y⟩ h
  have h := congrArg (fun g : GL (Block n) R => g.val) h
  rcases wreathTwo_c2_cases x with rfl | rfl <;>
    rcases wreathTwo_c2_cases y with rfl | rfl
  · simp only [wreathTwoBlockHom_val_one] at h
    obtain ⟨ha, _, _, hb⟩ := fromBlocks_inj.mp h
    exact SemidirectProduct.ext (Prod.ext (Subtype.ext (Units.ext ha)) (Subtype.ext (Units.ext hb))) rfl
  · rw [wreathTwoBlockHom_val_one, wreathTwoBlockHom_val_swap] at h
    exact (Units.ne_zero a.val (fromBlocks_inj.mp h).1).elim
  · rw [wreathTwoBlockHom_val_swap, wreathTwoBlockHom_val_one] at h
    exact (Units.ne_zero c.val (fromBlocks_inj.mp h).1.symm).elim
  · simp only [wreathTwoBlockHom_val_swap] at h
    obtain ⟨_, ha, hb, _⟩ := fromBlocks_inj.mp h
    exact SemidirectProduct.ext (Prod.ext (Subtype.ext (Units.ext ha)) (Subtype.ext (Units.ext hb))) rfl

/-- Realize the wreath product by the cyclic group of order two using
block diagonal matrices and a block interchange. -/
def wreathTwoGeneralLinearHom : WreathTwo S →* GL (Fin (n + n)) R :=
  (generalLinearGroupReindex R (finSumFinEquiv : Block n ≃ Fin (n + n))).toMonoidHom.comp
    (wreathTwoBlockHom R n S)

/-- Nonempty blocks distinguish the two wreath product cosets. -/
theorem wreathTwoGeneralLinearHom_injective [Nontrivial R] (hn : 0 < n) :
    Function.Injective (wreathTwoGeneralLinearHom R n S) :=
  (generalLinearGroupReindex R (finSumFinEquiv : Block n ≃ Fin (n + n))).injective.comp
    (wreathTwoBlockHom_injective R n S hn)

end Erdos1160

/-- info: 'Erdos1160.wreathTwoGeneralLinearHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.wreathTwoGeneralLinearHom_injective
