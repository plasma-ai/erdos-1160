module

public import Erdos1160.BinaryPivotCertificate
public import Erdos1160.HigmanQuadraticPolar
public import Erdos1160.HigmanThreeKernelKeyChecks
public import Erdos1160.HigmanThreeKernelTable

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Finset
open Erdos1160.BinaryPivot (bit bit_xor xorWords)

namespace Erdos1160.Higman

private abbrev Source := Fin 3 → ZMod 2
private abbrev Coord := Idx 3 → ZMod 2

private def pairs (i : Fin 6) : Idx 3 :=
  (![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
    ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 2), by decide⟩] : Fin 6 → Idx 3) i

private def position (p : Idx 3) : Fin 6 :=
  if p.val.1 = 0 then ⟨p.val.2.val, by omega⟩
  else if p.val.1 = 1 then if p.val.2 = 1 then 3 else 4 else 5

private def readQ (w : ℕ) : Coord := fun p => bit w (position p)

private def writeQ (v : Coord) : ℕ :=
  (v (pairs 0)).val + 2 * (v (pairs 1)).val + 4 * (v (pairs 2)).val +
    8 * (v (pairs 3)).val + 16 * (v (pairs 4)).val + 32 * (v (pairs 5)).val

private theorem read_write_q : ∀ v : Coord, readQ (writeQ v) = v := by
  decide +kernel

private theorem write_read_q_small : ∀ w : Fin 64, writeQ (readQ w.val) = w.val := by
  decide +kernel

private theorem write_read_q (w : ℕ) : writeQ (readQ w) = w % 64 := by
  have he : readQ w = readQ (w % 64) := by
    funext p
    simp only [readQ, bit]
    rw [show (64 : ℕ) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow]
    simp [(position p).isLt]
  rw [he]
  exact write_read_q_small ⟨w % 64, Nat.mod_lt _ (by decide)⟩

private theorem read_q_xor (a b : ℕ) : readQ (a ^^^ b) = readQ a + readQ b := by
  funext p
  exact bit_xor a b (position p)

private def sourceWord (v : Source) : ℕ := (v 0).val + 2 * (v 1).val + 4 * (v 2).val

private theorem bit_source_word : ∀ v : Source, bit (n := 3) (sourceWord v) = v := by
  decide +kernel

private theorem source_word_lt : ∀ v : Source, sourceWord v < 8 := by
  decide +kernel

private theorem source_word_cover (v : Source) : ∃ w : Fin 8, bit w.val = v :=
  ⟨⟨sourceWord v, source_word_lt v⟩, bit_source_word v⟩

private theorem bit_xor_words {n : ℕ} (words : List ℕ) (i : Fin n) :
    bit (xorWords words) i = (words.map fun w => bit w i).sum := by
  induction words with
  | nil => simp [xorWords, bit]
  | cons head tail ih =>
      change bit (head ^^^ xorWords tail) i = bit head i + (tail.map fun w => bit w i).sum
      rw [bit_xor, ih]

private theorem bit_apply_words {m n : ℕ} (b : Fin m → ℕ) (w : ℕ) (i : Fin n) :
    bit (threeKernelApplyWords b w) i = ∑ j : Fin m, bit w j * bit (b j) i := by
  rw [threeKernelApplyWords, bit_xor_words, List.map_ofFn, List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  cases hw : w.testBit j.val <;> simp [bit, hw]

private def sourceColumns (a : ℕ) (j : Fin 3) : ℕ := (a >>> (3 * j.val)) % 8

private def sourceLinear (a : ℕ) : Source →ₗ[ZMod 2] Source :=
  Fintype.linearCombination (ZMod 2) (fun j => bit (sourceColumns a j))

private theorem source_linear_bits (a w : ℕ) :
    sourceLinear a (bit w) = bit (threeKernelApplyWords (sourceColumns a) w) := by
  funext i
  rw [bit_apply_words]
  simp [sourceLinear, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem source_linear_unit (a : ℕ) (i : Fin 3) :
    sourceLinear a (bit (2 ^ i.val)) = bit (sourceColumns a i) := by
  have hbit : ∀ j : Fin 3, bit (n := 3) (2 ^ j.val) = Pi.single j 1 := by decide +kernel
  rw [hbit]
  simp [sourceLinear]

private def qWord (w : ℕ) : ℕ := writeQ (quadraticCoordinates (bit w))

private def qColumn (a : ℕ) (i : Fin 6) : ℕ :=
  let p := pairs i
  let u := sourceColumns a p.val.1
  let v := sourceColumns a p.val.2
  if p.val.1 = p.val.2 then qWord u else qWord (u ^^^ v) ^^^ qWord u ^^^ qWord v

private theorem read_q_unit :
    ∀ i : Fin 6, readQ (2 ^ i.val) =
      if (pairs i).val.1 = (pairs i).val.2 then
        quadraticCoordinates (bit (2 ^ (pairs i).val.1.val))
      else
        quadraticPolar (bit (2 ^ (pairs i).val.1.val)) (bit (2 ^ (pairs i).val.2.val)) := by
  decide +kernel

private theorem sub_eq_add_binary (x y : Coord) : x - y = x + y := by
  funext i
  exact (by decide +kernel : ∀ a b : ZMod 2, a - b = a + b) (x i) (y i)

private theorem read_q_column (a : ℕ) (A : AddAut Source)
    (hA : ∀ v : Source, A v = sourceLinear a v) (i : Fin 6) :
    readQ (qColumn a i) = quadraticCoordinateEquiv A (readQ (2 ^ i.val)) := by
  rw [read_q_unit]
  by_cases he : (pairs i).val.1 = (pairs i).val.2
  · simp only [qColumn, ite_eq_left he]
    rw [quadraticCoordinateEquiv_apply, hA, source_linear_unit]
    exact read_write_q _
  · simp only [qColumn, ite_eq_right he]
    rw [quadraticCoordinateEquiv_polar, hA, hA, source_linear_unit, source_linear_unit,
      read_q_xor, read_q_xor]
    simp only [qWord, read_write_q, quadraticPolar, sub_eq_add_binary]
    let u := sourceColumns a (pairs i).val.1
    let v := sourceColumns a (pairs i).val.2
    have hx : bit (n := 3) (u ^^^ v) = bit u + bit v := funext (bit_xor u v)
    rw [hx]

private theorem read_q_expand (w : ℕ) :
    readQ w = ∑ j : Fin 6, bit w j • readQ (2 ^ j.val) := by
  funext p
  simp only [readQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single (position p)]
  · simp [bit]
  · intro i _ hi
    have hn : i.val ≠ (position p).val := fun he => hi (Fin.ext he)
    simp [bit, hn]
  · simp

private theorem read_quadratic_apply (a : ℕ) (A : AddAut Source)
    (hA : ∀ v : Source, A v = sourceLinear a v) (w : ℕ) :
    readQ (threeKernelApplyWords (qColumn a) w) = quadraticCoordinateEquiv A (readQ w) := by
  conv_rhs => rw [read_q_expand w]
  simp only [map_sum, map_smul, ← read_q_column a A hA]
  funext p
  simpa only [readQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    bit_apply_words (qColumn a) w (position p)

private def wordMap (b : Fin 3 → ℕ) : Source →ₗ[ZMod 2] Coord :=
  Fintype.linearCombination (ZMod 2) (fun j => readQ (b j))

private theorem word_map_bits (b : Fin 3 → ℕ) (w : ℕ) :
    wordMap b (bit w) = readQ (threeKernelApplyWords b w) := by
  funext p
  rw [show readQ (threeKernelApplyWords b w) p = bit (threeKernelApplyWords b w) (position p) from rfl, bit_apply_words]
  simp [wordMap, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, readQ]

private theorem map_word_map (a : ℕ) (A : AddAut Source)
    (hA : ∀ v : Source, A v = sourceLinear a v) (b : Fin 3 → ℕ) :
    (quadraticCoordinateEquiv A).toLinearMap.comp (wordMap b) =
      wordMap (fun j => threeKernelApplyWords (qColumn a) (b j)) := by
  apply (Pi.basisFun (ZMod 2) (Fin 3)).ext
  intro i
  simpa [Pi.basisFun_apply, LinearMap.comp_apply, wordMap] using
    (read_quadratic_apply a A hA (b i)).symm

private theorem mem_kernel_words (b : Fin 3 → ℕ) (k : ℕ) :
    k ∈ threeKernelWords b ↔ ∃ v : Coord, v ∈ LinearMap.range (wordMap b) ∧ writeQ v = k := by
  simp only [threeKernelWords, mem_image, mem_univ, true_and, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨wordMap b (bit w.val), ⟨_, rfl⟩, by rw [word_map_bits, write_read_q]⟩
  · rintro ⟨v, ⟨u, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := source_word_cover u
    exact ⟨w, by rw [word_map_bits, write_read_q]⟩

private theorem kernel_key_eq_of_ranges_eq {b c : Fin 3 → ℕ}
    (h : LinearMap.range (wordMap b) = LinearMap.range (wordMap c)) :
    threeKernelKey b = threeKernelKey c := by
  have he : threeKernelWords b = threeKernelWords c := by
    ext k
    simp only [mem_kernel_words, h]
  rw [threeKernelKey, threeKernelKey, he]


private theorem source_matrix_injective_check : ∀ (i : Fin 168) (w : Fin 8),
    bit (n := 3) (threeKernelApplyWords (sourceColumns (threeKernelSourceMatrix i)) w.val) = 0 → w = 0 := by
  decide +kernel

private theorem source_matrix_injective (i : Fin 168) :
    Function.Injective (sourceLinear (threeKernelSourceMatrix i)) := by
  apply (injective_iff_map_eq_zero (sourceLinear (threeKernelSourceMatrix i))).mpr
  intro v hv
  obtain ⟨w, rfl⟩ := source_word_cover v
  rw [source_linear_bits] at hv
  have hw := source_matrix_injective_check i w hv
  subst w
  funext j
  simp [bit]

private noncomputable def sourceMatrixAut (i : Fin 168) : AddAut Source :=
  AddEquiv.ofBijective (sourceLinear (threeKernelSourceMatrix i)).toAddMonoidHom
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨source_matrix_injective i, rfl⟩)

private theorem source_matrix_aut_apply (i : Fin 168) (v : Source) :
    sourceMatrixAut i v = sourceLinear (threeKernelSourceMatrix i) v := rfl

private theorem kernel_seed_injective_check : ∀ (i : Fin 28) (w : Fin 8),
    readQ (threeKernelApplyWords (threeKernelSeed i) w.val) = 0 → w = 0 := by
  decide +kernel

private theorem kernel_seed_injective (i : Fin 28) :
    Function.Injective (wordMap (threeKernelSeed i)) := by
  apply (injective_iff_map_eq_zero (wordMap (threeKernelSeed i))).mpr
  intro v hv
  obtain ⟨w, rfl⟩ := source_word_cover v
  rw [word_map_bits] at hv
  have hw := kernel_seed_injective_check i w hv
  subst w
  funext j
  simp [bit]

private noncomputable def kernelSeed (i : Fin 28) : DimSubspace Coord 3 :=
  ⟨LinearMap.range (wordMap (threeKernelSeed i)), by
    rw [LinearMap.finrank_range_of_inj (kernel_seed_injective i),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩

set_option maxRecDepth 10000 in
private theorem packed_q_column_eq :
    ∀ (i : Fin 168) (j : Fin 6), threeKernelPackedQColumn i j = qColumn (threeKernelSourceMatrix i) j := by
  decide +kernel

private theorem image_words_eq (i : Fin 1395) :
    threeKernelImageWords i = fun j =>
      threeKernelApplyWords (qColumn (threeKernelSourceMatrix (threeKernelImageMatrix i))) (threeKernelSeed (threeKernelImageSeed i) j) := by
  unfold threeKernelImageWords
  rw [show threeKernelPackedQColumn (threeKernelImageMatrix i) = qColumn (threeKernelSourceMatrix (threeKernelImageMatrix i)) from
    funext (packed_q_column_eq (threeKernelImageMatrix i))]

private theorem kernel_image_range (i : Fin 1395) :
    (kernelSeed (threeKernelImageSeed i)).val.map (quadraticCoordinateEquiv (sourceMatrixAut (threeKernelImageMatrix i))).toLinearMap =
      LinearMap.range (wordMap (threeKernelImageWords i)) := by
  rw [image_words_eq]
  change (LinearMap.range (wordMap _)).map _ = _
  rw [← LinearMap.range_comp, map_word_map _ _ (source_matrix_aut_apply (threeKernelImageMatrix i))]

open Classical in
/-- The 28 seed classes exhaust the spanning Higman family in dimensions `(3,3)`. -/
theorem spanning_classes_three_three_card_le_twenty_eight :
    #((spanning 3 3).image (hclass 3 3)) ≤ 28 := by
  apply spanning_classes_three_three_card_le_of_injective_kernel_table kernelSeed threeKernelImageSeed
    (fun i => sourceMatrixAut (threeKernelImageMatrix i))
  intro i j hij
  dsimp only at hij
  rw [kernel_image_range, kernel_image_range] at hij
  exact three_kernel_key_strict_mono.injective (kernel_key_eq_of_ranges_eq hij)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.spanning_classes_three_three_card_le_twenty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.spanning_classes_three_three_card_le_twenty_eight
