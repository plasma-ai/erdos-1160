module

public import Erdos1160.CentralTwoColumnRankCount

/-!
# Finite labels for pivot certificates

The finite table checks use natural-number labels throughout. A compatibility
proof transports the checked words, column slots and pivot equations to the
group they enumerate.
-/

@[expose] public section

namespace Erdos1160

open BinaryEchelon BinaryPivot

/-- The word tree and generator-column indexing on a finite label set. -/
structure CentralTwoLabeledColumns (n d s : ℕ) where
  generator : Fin d → Fin n
  word : Fin n → List (Fin d)
  predecessor : Fin n → Fin n × Fin d
  slot : Fin s → Fin n × Fin d
  columnIndex : Fin n → Fin d → Option (Fin s)

namespace CentralTwoLabeledColumns

variable {n d s : ℕ} (w : CentralTwoLabeledColumns n d s)
variable (mul : Fin n → Fin n → Fin n) (one : Fin n)

/-- The stored predecessors agree with the words and multiplication. -/
def ValidWords : Prop :=
  w.word one = [] ∧ (∀ i, w.word (w.generator i) = [i]) ∧
  ∀ q, q ≠ one →
    q = mul (w.predecessor q).1 (w.generator (w.predecessor q).2) ∧
      w.word q = w.word (w.predecessor q).1 ++ [(w.predecessor q).2]

instance : Decidable (w.ValidWords mul one) := by
  unfold ValidWords
  infer_instance

/-- The slot lookup inverts the slots, with zero columns exactly on tree edges
used in the calculation. -/
def ValidSlots : Prop := ∀ a i, match w.columnIndex a i with
  | none => w.word (mul a (w.generator i)) = w.word a ++ [i]
  | some j => w.slot j = (a, i)

instance : Decidable (w.ValidSlots mul) := by
  unfold ValidSlots
  let (a : Fin n) (i : Fin d) : Decidable
      (match w.columnIndex a i with
      | none => w.word (mul a (w.generator i)) = w.word a ++ [i]
      | some j => w.slot j = (a, i)) := by split <;> infer_instance
  infer_instance

variable {Q : Type} [Group Q]

/-- Recover generator words from the checked predecessor table. -/
def generatorWords (e : Q ≃ Fin n) (hmul : ∀ a b, e (a * b) = mul (e a) (e b))
    (hone : e 1 = one) (hw : w.ValidWords mul one) : CentralTwoGeneratorWords Q (Fin d) := by
  let gen (i : Fin d) := e.symm (w.generator i)
  let word (q : Q) := w.word (e q)
  have hmul' (a b : Fin n) : e.symm (mul a b) = e.symm a * e.symm b := by
    apply e.injective
    rw [hmul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  have hstep (q : Q) (h : q ≠ 1) : ∃ p i, q = p * gen i ∧ word q = word p ++ [i] := by
    have h' : e q ≠ one := fun h' => h (e.injective (h'.trans hone.symm))
    obtain ⟨hp, hl⟩ := hw.2.2 (e q) h'
    let p := (w.predecessor (e q)).1
    let i := (w.predecessor (e q)).2
    refine ⟨e.symm p, i, ?_, ?_⟩
    · rw [← hmul', ← hp, e.symm_apply_apply]
    · simpa only [word, e.apply_symm_apply, p, i] using hl
  refine ⟨gen, word, ?_, ?_, ?_, hstep⟩
  · simpa only [word, hone] using hw.1
  · intro i
    simpa only [word, gen, e.apply_symm_apply] using hw.2.1 i
  · let size (a : Q) := (word a).length
    intro q
    induction q using WellFounded.induction (measure size).wf with
    | h q ih =>
        by_cases hq : q = 1
        · subst q
          simp only [word, hone, hw.1, List.map_nil, List.prod_nil]
        · obtain ⟨p, i, hp, hword⟩ := hstep q hq
          have hlen : size p < size q := by simp [size, hword]
          rw [hword, List.map_append, List.prod_append, ih p hlen, List.map_singleton,
            List.prod_singleton, hp]

/-- The numeric column walk uses packed exclusive-or for addition in characteristic two. -/
def walk (a : Fin n) : Fin n → List (Fin d) → ℕ
  | _, [] => 0
  | b, i :: tail =>
      ((w.columnIndex (mul a b) i).map unit).getD 0 ^^^ walk a (mul b (w.generator i)) tail

private theorem walk_eq (e : Q ≃ Fin n) (hmul : ∀ a b, e (a * b) = mul (e a) (e b))
    (a b : Q) (word : List (Fin d)) :
    (CentralTwoGeneratorWords.columnWalk
      (fun i => e.symm (w.generator i))
      (fun q i => PackedRow.ofIndex (w.columnIndex (e q) i)) a b word).bits =
        w.walk mul (e a) (e b) word := by
  induction word generalizing b with
  | nil => rfl
  | cons i word ih =>
      rw [CentralTwoGeneratorWords.columnWalk, walk]
      change (PackedRow.ofIndex _).bits ^^^
        (CentralTwoGeneratorWords.columnWalk
          (fun i => e.symm (w.generator i))
          (fun q i => PackedRow.ofIndex (w.columnIndex (e q) i))
          a (b * e.symm (w.generator i)) word).bits = _
      rw [ih, hmul, hmul, e.apply_symm_apply]
      cases w.columnIndex (mul (e a) (e b)) i <;> rfl

/-- The equation at a triple of labelled elements and one generator. -/
def equation (triple : ℕ → Fin n × Fin n × Fin d) (r : ℕ) : ℕ :=
  let (a, b, i) := triple r
  let c := mul a b
  let b' := mul b (w.generator i)
  w.walk mul a one (w.word b) ^^^
    ((w.columnIndex c i).map unit).getD 0 ^^^
    ((w.columnIndex b i).map unit).getD 0 ^^^
    w.walk mul a one (w.word b')

private theorem packed_equation_eq (e : Q ≃ Fin n) (hmul : ∀ a b, e (a * b) = mul (e a) (e b))
    (hone : e 1 = one) (hw : w.ValidWords mul one) (triple : ℕ → Fin n × Fin n × Fin d) :
    (w.generatorWords mul one e hmul hone hw).packedEquation
        (fun q i => w.columnIndex (e q) i)
        (fun r => (e.symm (triple r).1, e.symm (triple r).2.1, (triple r).2.2)) =
      w.equation mul one triple := by
  funext r
  rcases htriple : triple r with ⟨a, b, i⟩
  simp only [CentralTwoGeneratorWords.packedEquation, equation, htriple]
  change (CentralTwoGeneratorWords.assocRow
    (w.generatorWords mul one e hmul hone hw)
    (fun q j => PackedRow.ofIndex (w.columnIndex (e q) j)) (e.symm a) (e.symm b) i).bits = _
  simp only [CentralTwoGeneratorWords.assocRow, CentralTwoGeneratorWords.columnEval]
  let gen (j : Fin d) := e.symm (w.generator j)
  let put (q : Q) (j : Fin d) := PackedRow.ofIndex (w.columnIndex (e q) j)
  change
    ((CentralTwoGeneratorWords.columnWalk gen put (e.symm a) 1 (w.word (e (e.symm b)))).bits ^^^
      (put (e.symm a * e.symm b) i).bits ^^^ (put (e.symm b) i).bits ^^^
      (CentralTwoGeneratorWords.columnWalk gen put (e.symm a) 1
        (w.word (e (e.symm b * gen i)))).bits) = _
  simp only [gen, put, hmul, e.apply_symm_apply]
  rw [walk_eq w mul e hmul (e.symm a) 1 (w.word b),
    walk_eq w mul e hmul (e.symm a) 1 (w.word (mul b (w.generator i))),
    e.apply_symm_apply, hone]
  rfl

/-- A labelled pivot certificate bounds the binary extension classes. -/
theorem extension_count_le [Finite Q] (e : Q ≃ Fin n)
    (hmul : ∀ a b, e (a * b) = mul (e a) (e b)) (hone : e 1 = one)
    (hw : w.ValidWords mul one) (hs : w.ValidSlots mul)
    (triple : ℕ → Fin n × Fin n × Fin d) (free : List (Fin s)) (steps : List (BinaryEchelon.Step s))
    (hrows : checkRows (w.equation mul one triple) #[] steps = true)
    (hcols : checkColumns ⟨free.map fun j => (j, 0), #[]⟩ steps = true) (m : ℕ) :
    gWith (ExtensionOfKernelOrder 2 Q) m ≤ 2 ^ free.length := by
  let words := w.generatorWords mul one e hmul hone hw
  let index (q : Q) (j : Fin d) := w.columnIndex (e q) j
  let slots (j : Fin s) : Q × Fin d := (e.symm (w.slot j).1, (w.slot j).2)
  let tuple (r : ℕ) : Q × Q × Fin d :=
    (e.symm (triple r).1, e.symm (triple r).2.1, (triple r).2.2)
  have hvalid : words.ValidColumnSlots index slots := by
    intro a i
    have hs' := hs (e a) i
    change match w.columnIndex (e a) i with
      | none => words.word (a * words.generator i) = words.word a ++ [i]
      | some j => slots j = (a, i)
    cases h : w.columnIndex (e a) i with
    | none => simpa only [index, h, words, generatorWords, hmul, e.apply_symm_apply] using hs'
    | some j =>
        have hj : w.slot j = (e a, i) := by simpa only [h] using hs'
        change slots j = (a, i)
        simp only [slots, hj, e.symm_apply_apply]
  apply (words.gWith_extensionOfKernelOrder_two_le_normalized_cocycle_card m).trans
  apply words.card_normalized_cocycle_le_of_pivot_rows index slots hvalid tuple free steps ?_ hcols
  simpa only [words, index, tuple, packed_equation_eq] using hrows

/-- info: 'Erdos1160.CentralTwoLabeledColumns.extension_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_count_le

end CentralTwoLabeledColumns

end Erdos1160
