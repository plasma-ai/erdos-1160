module

public import Erdos1160.BinaryEchelonCertificate
public import Erdos1160.BinaryPackedRows
public import Erdos1160.CentralTwoGeneratorColumns

/-!
# Echelon certificates for central factor sets

Only the generator entries outside the word tree are variables. The same
word evaluation defines both each raw equation and the decoded factor set.
-/

@[expose] public section

namespace Erdos1160.CentralTwoGeneratorWords

open BinaryPivot

variable {Q I : Type*} [Group Q] {n : ℕ}
variable (w : CentralTwoGeneratorWords Q I)

/-- A generator column is a unit row when it is a variable and zero on a tree edge. -/
def packedColumns (index : Q → I → Option (Fin n)) (a : Q) (i : I) : PackedRow :=
  PackedRow.ofIndex (index a i)

/-- The packed generator associativity equation at the specified triple. -/
def packedEquation (index : Q → I → Option (Fin n)) (triple : ℕ → Q × Q × I) (r : ℕ) : ℕ :=
  (w.assocRow (packedColumns index) (triple r).1 (triple r).2.1 (triple r).2.2).bits

/-- The generator entries given by a packed column assignment. -/
def decodedColumns (index : Q → I → Option (Fin n)) (code : ℕ) (a : Q) (i : I) : ZMod 2 :=
  PackedRow.evaluate (bit (n := n) code) (packedColumns index a i)

/-- Decode a packed column assignment to a factor set candidate. -/
def decodedCocycle (index : Q → I → Option (Fin n)) (code : ℕ) (a b : Q) : ZMod 2 :=
  w.columnEval (decodedColumns index code) a b

/-- The variable table must invert the slots and omit only normalized tree edges. -/
def ValidColumnSlots (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I) : Prop :=
  ∀ a i, match index a i with
    | none => w.word (a * w.generator i) = w.word a ++ [i]
    | some j => slots j = (a, i)

/-- Every tree-normalized cocycle agrees with a decoded assignment checked by the echelon certificate. -/
theorem cocycle_complete_of_packed_check (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I)
    (hs : w.ValidColumnSlots index slots) (triple : ℕ → Q × Q × I)
    (basis : List (Fin n × ℕ)) (steps : List (BinaryEchelon.Step n))
    (hcheck : BinaryEchelon.check basis steps (w.packedEquation index triple) = true)
    {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c) (hz : w.ColumnsNormalized c) :
    ∃ k : Fin (2 ^ basis.length),
      c = w.decodedCocycle index ((Data.mk basis #[]).code k.val) := by
  let x (j : Fin n) := w.columns c (slots j).1 (slots j).2
  have hcol (a : Q) (i : I) :
      PackedRow.evaluate x (packedColumns index a i) = w.columns c a i := by
    rw [packedColumns, PackedRow.evaluate_ofIndex]
    have h := hs a i
    cases hidx : index a i with
    | none => exact (hz a i (by simpa only [hidx] using h)).symm
    | some j =>
        have he : slots j = (a, i) := by simpa only [hidx] using h
        change w.columns c (slots j).1 (slots j).2 = w.columns c a i
        rw [he]
  have hx (r : ℕ) : rowValue x (w.packedEquation index triple r) = 0 := by
    change PackedRow.evaluate x (w.assocRow (packedColumns index) _ _ _) = 0
    rw [w.map_assocRow]
    simp only [hcol]
    exact w.assocRow_eq_zero hc hz _ _ _
  obtain ⟨k, hk⟩ := BinaryEchelon.complete basis steps (w.packedEquation index triple) hcheck x hx
  have hcode : x = bit ((Data.mk basis #[]).code k.val) := funext hk
  refine ⟨k, funext fun a => funext fun b => ?_⟩
  rw [w.cocycle_eq_columnEval hc hz, decodedCocycle]
  have hcols : w.columns c = decodedColumns index ((Data.mk basis #[]).code k.val) := by
    funext q i
    rw [decodedColumns, ← hcode, hcol]
  rw [hcols]

end Erdos1160.CentralTwoGeneratorWords

/-- info: 'Erdos1160.CentralTwoGeneratorWords.cocycle_complete_of_packed_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.cocycle_complete_of_packed_check
