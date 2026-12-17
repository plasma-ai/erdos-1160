module

public import Erdos1160.RankFourChildKeyCount
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The action and square equations represented by the packed key count
-/

@[expose] public section

namespace Erdos1160.RankFourChildKeys

def decode (k : Fin 32) : ZMod 2 × (Fin 4 → ZMod 2) :=
  (if k.val.testBit 4 then 1 else 0, fun i => if k.val.testBit i.val then 1 else 0)

private theorem decode_surjective : Function.Surjective decode := by
  change ∀ k : ZMod 2 × (Fin 4 → ZMod 2), ∃ l : Fin 32, decode l = k
  decide +kernel

private theorem mask_equation (u v w x y : Bool) (k : Fin 32) :
    (((if u then 2863311530 else 0) ^^^ (if v then 3435973836 else 0) ^^^
      (if w then 4042322160 else 0) ^^^ (if x then 4278255360 else 0) ^^^
      (if y then 4294901760 else 0) : ℕ).testBit k.val = false) ↔
      (∑ i : Fin 4, (decode k).2 i * (if (![u, v, w, x] : Fin 4 → Bool) i then 1 else 0)) +
        (if y then 1 else 0) * (decode k).1 = 0 := by
  revert u v w x y k
  decide +kernel

private theorem failedMask_eq_false (width row a : ℕ) (k : Fin 32) :
    (failedMask width row a).testBit k.val = false ↔
      (∑ i : Fin 4, (decode k).2 i * (if rowBit width row a i.val then 1 else 0)) +
        (if rowBit width row a 4 then 1 else 0) * (decode k).1 = 0 := by
  have he : (![rowBit width row a 0, rowBit width row a 1,
    rowBit width row a 2, rowBit width row a 3] : Fin 4 → Bool) = (fun i : Fin 4 => rowBit width row a i.val) := by
    funext i
    fin_cases i <;> rfl
  simpa only [failedMask, he] using mask_equation (rowBit width row a 0) (rowBit width row a 1)
    (rowBit width row a 2) (rowBit width row a 3) (rowBit width row a 4) k

private theorem fold_failed (width a k : ℕ) (rows : List ℕ) (start : ℕ) :
    (rows.foldl (fun mask row => mask ||| failedMask width row a) start).testBit k = false ↔
      start.testBit k = false ∧ ∀ r ∈ rows, (failedMask width r a).testBit k = false := by
  induction rows generalizing start with
  | nil => simp
  | cons r rs ih => simp [List.foldl_cons, ih, Bool.or_eq_false_iff, and_assoc]

theorem feasibleMask_testBit (width : ℕ) (rows : List ℕ) (a : ℕ) (k : Fin 32) :
    (feasibleMask width rows a).testBit k.val = true ↔
      ∀ r ∈ rows, (∑ i : Fin 4, (decode k).2 i * (if rowBit width r a i.val then 1 else 0)) +
        (if rowBit width r a 4 then 1 else 0) * (decode k).1 = 0 := by
  have h : (4294967295 : ℕ).testBit k.val = true := by
    change (2^32-1 : ℕ).testBit k.val = true
    exact (Nat.testBit_two_pow_sub_one 32 k.val).trans (decide_eq_true k.isLt)
  simp [feasibleMask, h, fold_failed, failedMask_eq_false width _ a k]

/-- Every feasible square and marked action character has a distinct surviving key. -/
theorem card_feasible_parent_keys_le (width : ℕ) (rows : List ℕ) (a : ℕ) :
    Nat.card {k : ZMod 2 × (Fin 4 → ZMod 2) // ∀ r ∈ rows,
      (∑ i : Fin 4, k.2 i * (if rowBit width r a i.val then 1 else 0)) +
        (if rowBit width r a 4 then 1 else 0) * k.1 = 0} ≤ feasibleKeyCount width rows a := by
  classical
  let P (k : ZMod 2 × (Fin 4 → ZMod 2)) := ∀ r ∈ rows,
    (∑ i : Fin 4, k.2 i * (if rowBit width r a i.val then 1 else 0)) +
      (if rowBit width r a 4 then 1 else 0) * k.1 = 0
  let key (v : {k // P k}) := (decode_surjective v.val).choose
  have he (v : {k // P k}) : decode (key v) = v.val := (decode_surjective v.val).choose_spec
  let s := (Finset.range 32).filter fun k => (feasibleMask width rows a).testBit k = true
  let enc (v : {k // P k}) : s := ⟨(key v).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (key v).isLt, (feasibleMask_testBit width rows a (key v)).mpr (he v ▸ v.property)⟩⟩
  have hi : Function.Injective enc := by
    intro v w hv
    have hk : key v = key w := Fin.ext (congrArg Subtype.val hv)
    exact Subtype.ext ((he v).symm.trans ((congrArg decode hk).trans (he w)))
  have hs : s.card = feasibleKeyCount width rows a := by
    change ((List.range 32).filter (fun k => (feasibleMask width rows a).testBit k)).length = _
    rw [← List.countP_eq_length_filter]
    rfl
  exact (Nat.card_le_card_of_injective enc hi).trans_eq ((by rw [Nat.card_eq_fintype_card, Fintype.card_coe] : Nat.card s = s.card).trans hs)

end Erdos1160.RankFourChildKeys
