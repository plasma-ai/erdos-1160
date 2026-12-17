module

public import Mathlib.Data.List.Range

/-!
# Orbit certificates with bounded decreasing paths

A directed certificate points each nonroot vertex to a vertex of smaller
depth. A labelled reverse edge records the corresponding generator move.
Packing edges in blocks bounds the size of each closed check.
-/

@[expose] public section

namespace Erdos1160

/-- A relation containing the descending edges relates every vertex to a root. -/
theorem reaches_orbit_root_of_rank_decreases {T : Type*} {R : T → T → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (root : T → Bool) (next : T → T) (rank : T → ℕ)
    (hstep : ∀ x, root x = false → R x (next x) ∧ rank (next x) < rank x)
    (x : T) : ∃ y, root y = true ∧ R x y := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
    cases hx : root x with
    | true => exact ⟨x, hx, hrefl x⟩
    | false =>
      obtain ⟨he, hd⟩ := hstep x hx
      obtain ⟨y, hy, hreach⟩ := ih (next x) hd
      exact ⟨y, hy, htrans he hreach⟩

/-- Packed records store predecessor, label and depth in increasing bit order. -/
structure PackedOrbitForest where
  stateCount : ℕ
  generatorCount : ℕ
  stateWidth : ℕ
  generatorWidth : ℕ
  depthWidth : ℕ
  blockSize : ℕ
  blocks : Array ℕ

namespace PackedOrbitForest

variable (F : PackedOrbitForest)

/-- Decode the packed record of a vertex. -/
def entry (x : ℕ) : ℕ :=
  let width := F.stateWidth + F.generatorWidth + F.depthWidth
  (F.blocks.getD (x / F.blockSize) 0 >>> (width * (x % F.blockSize))) % 2 ^ width

/-- The recorded predecessor of a vertex. -/
def predecessor (x : ℕ) : ℕ := F.entry x % 2 ^ F.stateWidth

/-- The label of the recorded reverse edge. -/
def label (x : ℕ) : ℕ := (F.entry x >>> F.stateWidth) % 2 ^ F.generatorWidth

/-- The depth recorded for this vertex. Zero designates a root. -/
def depth (x : ℕ) : ℕ := F.entry x >>> (F.stateWidth + F.generatorWidth)

/-- Each valid nonroot record checks the label, the reverse move and the smaller depth.
A record of depth zero must be among the supplied roots. -/
def edgeCheck (root : ℕ → Bool) (step : ℕ → ℕ → ℕ) (x : ℕ) : Bool :=
  if F.depth x = 0 then root x
  else decide (F.predecessor x < F.stateCount) &&
    (decide (F.label x < F.generatorCount) &&
    (decide (F.depth (F.predecessor x) < F.depth x) &&
      (step (F.label x) (F.predecessor x) == x)))

/-- A last empty block is allowed when the state count is a multiple of the block size. -/
def blockCount : ℕ := F.stateCount / F.blockSize + 1

/-- Check the entries of one block, truncating the final block at the state count. -/
def blockCheck (root : ℕ → Bool) (step : ℕ → ℕ → ℕ) (block : ℕ) : Bool :=
  let start := block * F.blockSize
  (List.range' start (min F.blockSize (F.stateCount - start))).all (F.edgeCheck root step)

/-- The block checks cover every vertex. -/
theorem edgeCheck_of_blockChecks (root : ℕ → Bool) (step : ℕ → ℕ → ℕ)
    (hblock : 0 < F.blockSize)
    (hchecks : ∀ block : Fin F.blockCount, F.blockCheck root step block.val = true)
    (x : Fin F.stateCount) : F.edgeCheck root step x.val = true := by
  let block := x.val / F.blockSize
  have hblock' : block < F.blockCount := Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)
  have hstart : block * F.blockSize ≤ x.val := Nat.div_mul_le_self _ _
  have hstop : x.val < block * F.blockSize + F.blockSize := by
    have h := Nat.mod_lt x.val hblock
    have hsum : x.val % F.blockSize + block * F.blockSize = x.val :=
      Nat.mod_add_div' x.val F.blockSize
    omega
  have hmem : x.val ∈ List.range' (block * F.blockSize)
      (min F.blockSize (F.stateCount - block * F.blockSize)) := by
    rw [List.mem_range'_1]
    have hx := x.isLt
    omega
  exact (List.all_eq_true.mp (hchecks ⟨block, hblock'⟩)) _ hmem

/-- Checked reverse generator edges give an orbit representative in the root list. -/
theorem reaches_root {R : Fin F.stateCount → Fin F.stateCount → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (root : ℕ → Bool) (step : ℕ → ℕ → ℕ)
    (hmove : ∀ (g : ℕ) (x y : Fin F.stateCount), g < F.generatorCount →
      step g y.val = x.val → R x y)
    (hblock : 0 < F.blockSize)
    (hchecks : ∀ block : Fin F.blockCount, F.blockCheck root step block.val = true)
    (x : Fin F.stateCount) : ∃ y, root y.val = true ∧ R x y := by
  let isRoot (i : Fin F.stateCount) := decide (F.depth i.val = 0)
  let next (i : Fin F.stateCount) : Fin F.stateCount :=
    if h : F.predecessor i.val < F.stateCount then ⟨F.predecessor i.val, h⟩ else i
  have hstep (i : Fin F.stateCount) (hi : isRoot i = false) :
      R i (next i) ∧ F.depth (next i).val < F.depth i.val := by
    have hd : F.depth i.val ≠ 0 := by simpa [isRoot] using hi
    have he := F.edgeCheck_of_blockChecks root step hblock hchecks i
    simp only [edgeCheck, hd, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨hp, hg, hdepth, hnext⟩ := he
    have hn : (next i).val = F.predecessor i.val := by simp [next, hp]
    exact ⟨hmove (F.label i.val) i (next i) hg (by simpa [hn] using hnext), by simpa [hn] using hdepth⟩
  obtain ⟨y, hy, hreach⟩ :=
    reaches_orbit_root_of_rank_decreases hrefl htrans isRoot next (fun i => F.depth i.val) hstep x
  have hd : F.depth y.val = 0 := by simpa [isRoot] using hy
  have he := F.edgeCheck_of_blockChecks root step hblock hchecks y
  exact ⟨y, by simpa only [edgeCheck, hd, ite_true] using he, hreach⟩

end PackedOrbitForest

end Erdos1160
