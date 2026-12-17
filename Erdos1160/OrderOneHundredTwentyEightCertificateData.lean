module

public import Erdos1160.BinaryEchelonCertificate

/-!
# Packed order-128 central extension certificates

A chart supplies generator words for an order-64 quotient, then records
the pivot rows of the associativity system for binary central extensions.
-/

@[expose] public section

namespace Erdos1160

/-- The words and elimination rows of one order-64 quotient chart. -/
structure Order128RootChart where
  parentIndex : Fin 90
  parentRoot : ℕ
  rankMinusOne : ℕ
  packedGenerators : ℕ
  wordBits : ℕ
  packedWords : ℕ
  packedPredecessors : ℕ
  packedSlots : ℕ
  packedSlotLookup : ℕ
  freeCount : ℕ
  packedFree : ℕ
  stepCount : ℕ
  /-- A block holds the headers and reduced words of at most sixteen steps. -/
  stepBlocks : Array (ℕ × ℕ)
  /-- Each block holds up to thirty-two one-byte source step indices. -/
  sourceBlocks : Array ℕ
  deriving Inhabited

namespace Order128RootChart

/-- Read the field at a fixed-width offset, starting with the least significant field. -/
def packedField (code width index : ℕ) : ℕ :=
  (code >>> (width * index)) % 2 ^ width

def rank (chart : Order128RootChart) : ℕ := chart.rankMinusOne + 1

theorem rank_pos (chart : Order128RootChart) : 0 < chart.rank := Nat.succ_pos _

def generator (chart : Order128RootChart) (g : Fin chart.rank) : Fin 64 :=
  Fin.ofNat 64 (packedField chart.packedGenerators 6 g.val)

def word (chart : Order128RootChart) (x : Fin 64) : List (Fin chart.rank) :=
  let code := packedField chart.packedWords chart.wordBits x.val
  let : NeZero chart.rank := ⟨chart.rank_pos.ne'⟩
  (List.range (packedField code 6 0)).map fun j => Fin.ofNat chart.rank (packedField (code >>> 6) 2 j)

def predecessor (chart : Order128RootChart) (x : Fin 64) : Fin 64 × Fin chart.rank :=
  let code := packedField chart.packedPredecessors 8 x.val
  let : NeZero chart.rank := ⟨chart.rank_pos.ne'⟩
  (Fin.ofNat 64 code, Fin.ofNat chart.rank (code >>> 6))

def slotCount (chart : Order128RootChart) : ℕ := 64 * chart.rank - 63

theorem slotCount_pos (chart : Order128RootChart) : 0 < chart.slotCount := by
  have hr := chart.rank_pos
  unfold slotCount
  omega

def slot (chart : Order128RootChart) (j : Fin chart.slotCount) : Fin 64 × Fin chart.rank :=
  let code := packedField chart.packedSlots 8 j.val
  let : NeZero chart.rank := ⟨chart.rank_pos.ne'⟩
  (Fin.ofNat 64 (code / chart.rank), Fin.ofNat chart.rank code)

def columnIndex (chart : Order128RootChart) (a : Fin 64) (g : Fin chart.rank) :
    Option (Fin chart.slotCount) :=
  let j := packedField chart.packedSlotLookup 8 (chart.rank * a.val + g.val)
  if hj : j < chart.slotCount then some ⟨j, hj⟩ else none

def free (chart : Order128RootChart) : List (Fin chart.slotCount) :=
  let : NeZero chart.slotCount := ⟨chart.slotCount_pos.ne'⟩
  (List.range chart.freeCount).map fun j => Fin.ofNat chart.slotCount (packedField chart.packedFree 8 j)

/-- Decode one echelon step from its header and source blocks. -/
def step (chart : Order128RootChart) (j : ℕ) : BinaryEchelon.Step chart.slotCount :=
  let block := chart.stepBlocks[j / 16]!
  let header := packedField block.1 46 (j % 16)
  let firstSource := (header >>> 30) % 65536
  let sourceCount := (header >>> 22) % 256
  let sources := (List.range sourceCount).map fun k =>
    let i := firstSource + k
    packedField (chart.sourceBlocks[i / 32]!) 8 (i % 32)
  let : NeZero chart.slotCount := ⟨chart.slotCount_pos.ne'⟩
  ⟨Fin.ofNat chart.slotCount (header % 256), (header >>> 8) % 16384, sources,
    packedField block.2 chart.slotCount (j % 16)⟩

def steps (chart : Order128RootChart) : List (BinaryEchelon.Step chart.slotCount) :=
  (List.range chart.stepCount).map chart.step

@[simp] theorem free_length (chart : Order128RootChart) : chart.free.length = chart.freeCount := by
  simp [free]

@[simp] theorem steps_length (chart : Order128RootChart) : chart.steps.length = chart.stepCount := by
  simp [steps]

end Order128RootChart

end Erdos1160
