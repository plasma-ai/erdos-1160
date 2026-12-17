module

public import Erdos1160.EightTwoTwoPackedActionProfiles

import all Erdos1160.EightTwoTwoPackedActionProfiles
import Erdos1160.HigmanGaussianExact
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Exhaustion by the packed binary action profiles

Each row spans a subspace of its indexed dimension. Distinct masks give
distinct subspaces, and the row counts equal the Gaussian coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local instance eightTwoTwoProfilePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- XOR of two labels stays within their packed width. -/
def eightTwoTwoPackedActionXor {width : ℕ} (x y : Fin (2 ^ width)) : Fin (2 ^ width) :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

private def eightTwoTwoLabelEquiv (width : ℕ) : Fin (2 ^ width) ≃ (Fin width → ZMod 2) where
  toFun x := BinaryPivot.bit x.val
  invFun v := ⟨packBinaryCoefficients v, packBinaryCoefficients_lt v⟩
  left_inv x := Fin.ext (eightTwoTwo_pack_bit x.isLt)
  right_inv := bit_packBinaryCoefficients

private def eightTwoTwoRowLinearMap {width rank : ℕ} (row : EightTwoTwoPackedActionRow width rank) :
    (Fin rank → ZMod 2) →ₗ[ZMod 2] (Fin width → ZMod 2) :=
  let f : (Fin rank → ZMod 2) →+ (Fin width → ZMod 2) :=
    { toFun := fun v => eightTwoTwoLabelEquiv width (row.word v)
      map_zero' := by
        funext j
        change BinaryPivot.bit (row.word 0).val j = 0
        rw [row.word_zero]
        simp [BinaryPivot.bit]
      map_add' := by
        intro u v
        funext j
        change BinaryPivot.bit (row.word (u + v)).val j =
          BinaryPivot.bit (row.word u).val j + BinaryPivot.bit (row.word v).val j
        rw [row.word_add, BinaryPivot.bit_xor] }
  f.toZModLinearMap 2

private def eightTwoTwoRowSubspace {width rank : ℕ} (row : EightTwoTwoPackedActionRow width rank)
    (hword : Function.Injective row.word) : Higman.DimSubspace (Fin width → ZMod 2) rank :=
  ⟨LinearMap.range (eightTwoTwoRowLinearMap row), by
    have h : Function.Injective (eightTwoTwoRowLinearMap row) :=
      (eightTwoTwoLabelEquiv width).injective.comp hword
    rw [LinearMap.finrank_range_of_inj h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩

private theorem eightTwoTwo_mem_rowSubspace {width rank : ℕ} (row : EightTwoTwoPackedActionRow width rank)
    (hword : Function.Injective row.word) (x : Fin (2 ^ width)) :
    eightTwoTwoLabelEquiv width x ∈ (eightTwoTwoRowSubspace row hword).val ↔
      ∃ v, row.word v = x := by
  change (eightTwoTwoLabelEquiv width x ∈ LinearMap.range (eightTwoTwoRowLinearMap row)) ↔ _
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (eightTwoTwoLabelEquiv width).injective hv⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

private def eightTwoTwoClosedSubspace {width : ℕ} (b : Fin (2 ^ width) → Bool)
    (hb : b ⟨0, Nat.two_pow_pos _⟩ = true)
    (hxor : ∀ x y, b x = true → b y = true →
      b (eightTwoTwoPackedActionXor (width := width) x y) = true) :
    Submodule (ZMod 2) (Fin width → ZMod 2) := by
  let e := eightTwoTwoLabelEquiv width
  have hzero : b (e.symm 0) = true := by
    have he : e.symm 0 = ⟨0, Nat.two_pow_pos _⟩ := by
      apply Fin.ext
      exact (packBinaryCoefficients_eq_zero_iff _).mpr rfl
    rwa [he]
  refine
    { carrier := {v | b (e.symm v) = true}
      zero_mem' := hzero
      add_mem' := ?_
      smul_mem' := ?_ }
  · intro u v hu hv
    change b (e.symm (u + v)) = true
    have he : e.symm (u + v) = eightTwoTwoPackedActionXor (width := width) (e.symm u) (e.symm v) :=
      Fin.ext (eightTwoTwo_pack_xor u v)
    rw [he]
    exact hxor _ _ hu hv
  · intro a v hv
    change b (e.symm v) = true at hv
    change b (e.symm (a • v)) = true
    have ha : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
    rcases ha a with rfl | rfl
    · simpa only [zero_smul] using hzero
    · simpa only [one_smul] using hv

private theorem eightTwoTwo_packed_action_profile_cover
    {width : ℕ} (count : Fin (width + 1) → ℕ)
    (row : (r : Fin (width + 1)) → Fin (count r) → EightTwoTwoPackedActionRow width r.val)
    (hcount : ∀ r, count r = Higman.gaussCard width r.val)
    (hmask : ∀ r, Function.Injective (fun i => (row r i).mask))
    (hbound : ∀ r i, (row r i).mask < 2 ^ (2 ^ width))
    (hword : ∀ r i, Function.Injective (row r i).word)
    (hmem : ∀ r i (x : Fin (2 ^ width)),
      (row r i).mask.testBit x.val = true ↔ ∃ v, (row r i).word v = x)
    (b : Fin (2 ^ width) → Bool) (hb : b ⟨0, Nat.two_pow_pos _⟩ = true)
    (hxor : ∀ x y, b x = true → b y = true →
      b (eightTwoTwoPackedActionXor (width := width) x y) = true) :
    ∃ (r : Fin (width + 1)) (i : Fin (count r)),
      ∀ x : Fin (2 ^ width), (row r i).mask.testBit x.val = b x := by
  classical
  let V := Fin width → ZMod 2
  let W : Submodule (ZMod 2) V := eightTwoTwoClosedSubspace b hb hxor
  let r : Fin (width + 1) := ⟨Module.finrank (ZMod 2) W, by
    have h := Submodule.finrank_le W
    change Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (Fin width → ZMod 2) at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact Nat.lt_succ_of_le h⟩
  let f (i : Fin (count r)) : Higman.DimSubspace V r.val := eightTwoTwoRowSubspace (row r i) (hword r i)
  have hf : Function.Injective f := by
    intro i j hij
    apply hmask r
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 2 ^ width
    · let a : Fin (2 ^ width) := ⟨x, hx⟩
      apply Bool.eq_iff_iff.mpr
      calc
        ((row r i).mask.testBit x : Prop) ↔ ∃ v, (row r i).word v = a := hmem r i a
        _ ↔ eightTwoTwoLabelEquiv width a ∈ (f i).val :=
          (eightTwoTwo_mem_rowSubspace (row r i) (hword r i) a).symm
        _ ↔ eightTwoTwoLabelEquiv width a ∈ (f j).val := by rw [hij]
        _ ↔ ∃ v, (row r j).word v = a := eightTwoTwo_mem_rowSubspace (row r j) (hword r j) a
        _ ↔ ((row r j).mask.testBit x : Prop) := (hmem r j a).symm
    · have hx' : 2 ^ width ≤ x := Nat.le_of_not_gt hx
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hx'
      rw [Nat.testBit_lt_two_pow ((hbound r i).trans_le hp),
        Nat.testBit_lt_two_pow ((hbound r j).trans_le hp)]
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective
  let : Fintype (Higman.DimSubspace V r.val) := Fintype.ofFinite _
  have hsur : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, ?_⟩).2
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hcount r
  obtain ⟨i, hi⟩ := hsur (⟨W, rfl⟩ : Higman.DimSubspace V r.val)
  have hW : (f i).val = W := congrArg Subtype.val hi
  refine ⟨r, i, fun x => Bool.eq_iff_iff.mpr ?_⟩
  calc
    ((row r i).mask.testBit x.val : Prop) ↔ ∃ v, (row r i).word v = x := hmem r i x
    _ ↔ eightTwoTwoLabelEquiv width x ∈ (f i).val :=
      (eightTwoTwo_mem_rowSubspace (row r i) (hword r i) x).symm
    _ ↔ (b x : Prop) := by
      rw [hW]
      change b ((eightTwoTwoLabelEquiv width).symm (eightTwoTwoLabelEquiv width x)) = true ↔ b x = true
      rw [(eightTwoTwoLabelEquiv width).symm_apply_apply]

private abbrev eightTwoTwoAdjacentMasks {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ i : Fin (n - 1), f ⟨i.val, by have hi := i.isLt; omega⟩ <
    f ⟨i.val + 1, by have hi := i.isLt; omega⟩

private theorem eightTwoTwo_mask_injective_of_adjacent {n : ℕ} (f : Fin n → ℕ)
    (h : eightTwoTwoAdjacentMasks f) : Function.Injective f := by
  cases n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ n =>
      refine ((Fin.strictMono_iff_lt_succ (f := f)).mpr ?_).injective
      intro i
      exact h ⟨i.val, by simp⟩

private theorem eightTwoTwo_top_profile_adjacent (r : Fin 5) :
    eightTwoTwoAdjacentMasks (fun i => (eightTwoTwoTopProfile r i).mask) := by
  fin_cases r <;> decide +kernel

private theorem eightTwoTwo_shear_profile_adjacent (r : Fin 6) :
    eightTwoTwoAdjacentMasks (fun i => (eightTwoTwoShearProfile r i).mask) := by
  fin_cases r <;> decide +kernel

private theorem eightTwoTwo_top_profile_mask_bound (r : Fin 5) :
    ∀ i, (eightTwoTwoTopProfile r i).mask < 2 ^ 16 := by
  fin_cases r <;> decide +kernel

private theorem eightTwoTwo_shear_profile_mask_bound (r : Fin 6) :
    ∀ i, (eightTwoTwoShearProfile r i).mask < 2 ^ 32 := by
  fin_cases r <;> decide +kernel

private theorem eightTwoTwo_top_profile_gaussCard (r : Fin 5) :
    eightTwoTwoTopProfileCount r = Higman.gaussCard 4 r.val := by
  rw [Higman.gaussCard_eq_product_div (Nat.le_of_lt_succ r.isLt)]
  fin_cases r <;> decide +kernel

private theorem eightTwoTwo_shear_profile_gaussCard (r : Fin 6) :
    eightTwoTwoShearProfileCount r = Higman.gaussCard 5 r.val := by
  rw [Higman.gaussCard_eq_product_div (Nat.le_of_lt_succ r.isLt)]
  fin_cases r <;> decide +kernel

/-- Every XOR-closed top label set containing the identity is a table row. -/
theorem eightTwoTwo_top_profile_cover (b : Fin 16 → Bool) (hb : b 0 = true)
    (hxor : ∀ x y, b x = true → b y = true →
      b (eightTwoTwoPackedActionXor (width := 4) x y) = true) :
    ∃ (r : Fin 5) (i : Fin (eightTwoTwoTopProfileCount r)),
      ∀ x : Fin 16, (eightTwoTwoTopProfile r i).mask.testBit x.val = b x :=
  eightTwoTwo_packed_action_profile_cover eightTwoTwoTopProfileCount eightTwoTwoTopProfile
    eightTwoTwo_top_profile_gaussCard
    (fun r => eightTwoTwo_mask_injective_of_adjacent _ (eightTwoTwo_top_profile_adjacent r))
    eightTwoTwo_top_profile_mask_bound eightTwoTwo_top_profile_word_injective
    eightTwoTwo_top_profile_mem_iff b hb hxor

/-- Every XOR-closed shear label set containing the identity is a table row. -/
theorem eightTwoTwo_shear_profile_cover (b : Fin 32 → Bool) (hb : b 0 = true)
    (hxor : ∀ x y, b x = true → b y = true →
      b (eightTwoTwoPackedActionXor (width := 5) x y) = true) :
    ∃ (r : Fin 6) (i : Fin (eightTwoTwoShearProfileCount r)),
      ∀ x : Fin 32, (eightTwoTwoShearProfile r i).mask.testBit x.val = b x :=
  eightTwoTwo_packed_action_profile_cover eightTwoTwoShearProfileCount eightTwoTwoShearProfile
    eightTwoTwo_shear_profile_gaussCard
    (fun r => eightTwoTwo_mask_injective_of_adjacent _ (eightTwoTwo_shear_profile_adjacent r))
    eightTwoTwo_shear_profile_mask_bound eightTwoTwo_shear_profile_word_injective
    eightTwoTwo_shear_profile_mem_iff b hb hxor

end Erdos1160
