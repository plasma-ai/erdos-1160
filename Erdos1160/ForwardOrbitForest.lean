module

public import Erdos1160.PackedOrbitForest
public import Mathlib.Data.Set.Card

/-!
# Forward orbit certificates

Each labelled edge transports a realized model from a vertex to its
predecessor. The cover only needs to realize the vertices it reaches.
-/

@[expose] public section

namespace Erdos1160.PackedOrbitForest

variable (F : PackedOrbitForest)

/-- A nonroot record checks the label, the forward move, and the smaller depth. -/
def forwardEdgeCheck (root : ℕ → Bool) (step : ℕ → ℕ → ℕ) (x : ℕ) : Bool :=
  if F.depth x = 0 then root x
  else decide (F.predecessor x < F.stateCount) &&
    (decide (F.label x < F.generatorCount) &&
    (decide (F.depth (F.predecessor x) < F.depth x) &&
      (step (F.label x) x == F.predecessor x)))

/-- Check one block of the forward orbit certificate. -/
def forwardBlockCheck (root : ℕ → Bool) (step : ℕ → ℕ → ℕ) (block : ℕ) : Bool :=
  let start := block * F.blockSize
  (List.range' start (min F.blockSize (F.stateCount - start))).all (F.forwardEdgeCheck root step)

private theorem forwardEdgeCheck_of_blockChecks (root : ℕ → Bool) (step : ℕ → ℕ → ℕ)
    (hblock : 0 < F.blockSize)
    (hchecks : ∀ block : Fin F.blockCount, F.forwardBlockCheck root step block.val = true)
    (x : Fin F.stateCount) : F.forwardEdgeCheck root step x.val = true := by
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

/-- A realized object can be covered by a root whenever every forward move
preserves the objects covered by its source. -/
theorem forward_covers {A : Type*} (root : ℕ → Bool) (step : ℕ → ℕ → ℕ)
    (covers : Fin F.stateCount → A → Prop)
    (hmove : ∀ (g : ℕ) (x y : Fin F.stateCount), g < F.generatorCount →
      step g x.val = y.val → ∀ a, covers x a → covers y a)
    (hblock : 0 < F.blockSize)
    (hchecks : ∀ block : Fin F.blockCount, F.forwardBlockCheck root step block.val = true)
    {x : Fin F.stateCount} {a : A} (hx : covers x a) :
    ∃ y : Fin F.stateCount, root y.val = true ∧ covers y a := by
  let isRoot (i : Fin F.stateCount) := decide (F.depth i.val = 0)
  let next (i : Fin F.stateCount) : Fin F.stateCount :=
    if h : F.predecessor i.val < F.stateCount then ⟨F.predecessor i.val, h⟩ else i
  let R (u v : Fin F.stateCount) := ∀ b, covers u b → covers v b
  have hstep (i : Fin F.stateCount) (hi : isRoot i = false) :
      R i (next i) ∧ F.depth (next i).val < F.depth i.val := by
    have hd : F.depth i.val ≠ 0 := by simpa [isRoot] using hi
    have he := F.forwardEdgeCheck_of_blockChecks root step hblock hchecks i
    simp only [forwardEdgeCheck, hd, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨hp, hg, hdepth, hnext⟩ := he
    have hn : (next i).val = F.predecessor i.val := by simp [next, hp]
    refine ⟨hmove (F.label i.val) i (next i) hg ?_, ?_⟩
    · rw [hn, hnext]
    · rwa [hn]
  obtain ⟨y, hy, hreach⟩ := reaches_orbit_root_of_rank_decreases
    (R := R) (fun _ _ h => h) (by
      intro u v w huv hvw b hb
      exact hvw b (huv b hb))
    isRoot next (fun i => F.depth i.val) hstep x
  have hd : F.depth y.val = 0 := by simpa [isRoot] using hy
  have he := F.forwardEdgeCheck_of_blockChecks root step hblock hchecks y
  exact ⟨y, by simpa only [forwardEdgeCheck, hd, ite_true] using he, hreach a hx⟩

/-- If each realized state covers at most one object, a list of roots bounds
the number of covered objects. Unrealized roots can be omitted from the list. -/
theorem ncard_le_length_of_forward_cover {A : Type*} (S : Set A) (roots : List ℕ)
    (root : ℕ → Bool) (step : ℕ → ℕ → ℕ) (covers : Fin F.stateCount → A → Prop)
    (hmove : ∀ (g : ℕ) (x y : Fin F.stateCount), g < F.generatorCount →
      step g x.val = y.val → ∀ a, covers x a → covers y a)
    (hblock : 0 < F.blockSize)
    (hchecks : ∀ block : Fin F.blockCount, F.forwardBlockCheck root step block.val = true)
    (hroot : ∀ {x a}, root x.val = true → covers x a → x.val ∈ roots)
    (hunique : ∀ {x a b}, covers x a → covers x b → a = b)
    (hcover : ∀ a ∈ S, ∃ x, covers x a) : S.ncard ≤ roots.length := by
  classical
  have hw (a : S) : ∃ i : Fin roots.length, ∃ x : Fin F.stateCount,
      roots.get i = x.val ∧ covers x a.val := by
    obtain ⟨x, hx⟩ := hcover a.val a.property
    obtain ⟨y, hy, ha⟩ := F.forward_covers root step covers hmove hblock hchecks hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hroot hy ha)
    exact ⟨i, y, hi, ha⟩
  let index (a : S) : Fin roots.length := (hw a).choose
  have hi : Function.Injective index := by
    intro a b hab
    obtain ⟨x, hx, ha⟩ := (hw a).choose_spec
    obtain ⟨y, hy, hb⟩ := (hw b).choose_spec
    have hxy : x = y := Fin.ext (hx.symm.trans ((congrArg roots.get hab).trans hy))
    exact Subtype.ext (hunique ha (hxy ▸ hb))
  have hcard := Nat.card_le_card_of_injective index hi
  simpa only [Nat.card_coe_set_eq, Nat.card_fin] using hcard

end Erdos1160.PackedOrbitForest

/-- info: 'Erdos1160.PackedOrbitForest.ncard_le_length_of_forward_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PackedOrbitForest.ncard_le_length_of_forward_cover
