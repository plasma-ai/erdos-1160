module

import all Erdos1160.OrderEightSemidihedralActionData
public import Erdos1160.TernarySylowTwoOrderEightHoms
import all Erdos1160.TernarySylowTwoOrderEightHoms
import all Erdos1160.TernarySylowTwoMatrices
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Source changes of generators for semidihedral action models
-/

@[expose] public section

namespace Erdos1160

private abbrev Code := Fin 8 × Bool

private def decodeLabel (a : Fin 16) : Code := (Fin.ofNat 8 a.val, decide (8 ≤ a.val))

private abbrev raw (k : Fin 264) := orderEightSemidihedralWitnesses k

private def rowTuple (k : Fin 264) (j : Fin 3) : Code :=
  decodeLabel ((raw k).2.1 (orderEightGen (raw k).1 j))

private def rowKey (k : Fin 264) : Fin 5 × (Fin 3 → Code) :=
  ((raw k).1, rowTuple k)

private def rowRelabel (k : Fin 264) := orderEightSourceRelabelings (raw k).2.2.2

private def rowRepresentative (k : Fin 264) := orderEightSemidihedralActions (raw k).2.2.1

private def RowValid (k : Fin 264) : Prop :=
  admissible (raw k).1 (rowTuple k) ∧
    ∀ x : Fin 8, codeWord (raw k).1 (rowTuple k) x = decodeLabel ((raw k).2.1 x)

private instance (k : Fin 264) : Decidable (RowValid k) := by
  let : Decidable (admissible (raw k).1 (rowTuple k)) := by
    unfold admissible
    infer_instance
  let : DecidablePred (fun x : Fin 8 =>
      codeWord (raw k).1 (rowTuple k) x = decodeLabel ((raw k).2.1 x)) := fun _ => inferInstance
  unfold RowValid
  infer_instance

private def labelCode (a : Code) : ℕ := a.1.val + if a.2 then 8 else 0

private def keyCode (q : Fin 5 × (Fin 3 → Code)) : ℕ :=
  q.1.val * 16 ^ 3 + labelCode (q.2 0) * 16 ^ 2 + labelCode (q.2 1) * 16 + labelCode (q.2 2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem row_codes_increasing : ∀ j : Fin 263,
    keyCode (rowKey j.castSucc) < keyCode (rowKey j.succ) := by
  decide +kernel

private theorem row_key_injective : Function.Injective rowKey := by
  have hmono : StrictMono (keyCode ∘ rowKey) := Fin.strictMono_iff_lt_succ.2 row_codes_increasing
  intro x y h
  exact hmono.injective (congrArg keyCode h)

private def RowRelabeled (k : Fin 264) : Prop :=
    (rowRepresentative k).1 = (raw k).1 ∧
      (∀ x y : Fin 8, rowRelabel k (parentMul (raw k).1 x y) =
        parentMul (raw k).1 (rowRelabel k x) (rowRelabel k y)) ∧
      (∀ x y : Fin 8, rowRelabel k x = rowRelabel k y → x = y) ∧
      ∀ x : Fin 8, (rowRepresentative k).2 x = (raw k).2.1 (rowRelabel k x)

private instance (k : Fin 264) : Decidable (RowRelabeled k) := by
  unfold RowRelabeled
  infer_instance

private def rowBlock (b : Fin 11) (r : Fin 24) : Fin 264 :=
  ⟨b.val * 24 + r.val, by omega⟩

end Erdos1160
