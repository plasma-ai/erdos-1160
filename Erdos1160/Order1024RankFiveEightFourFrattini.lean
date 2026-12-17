module

public import Erdos1160.EightFourActionCharts

import all Erdos1160.EightFourAutomorphisms
import all Erdos1160.EightFourActionTable
import all Erdos1160.NormalizedElementaryActiveExtension
import Erdos1160.AbelianExtensionTripleSwap
import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SingleActiveExtension
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Rank-five groups with cyclic eight times cyclic four Frattini subgroup

Normalize each square independently by changing its lift. The two
square collection identities bound the swap coefficients.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local notation "N" => EightFourKernel
local notation "Q" => RankFiveMixedBinaryQuotient

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × ZMod 4))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 4))

private def coordinate (z : N) : ℕ := 4 * z.toAdd.1.val + z.toAdd.2.val

private def squareRecord (i : Index) (a : N) : Prop :=
  eightFourNormalizedSquareMasks[i.val]!.testBit (coordinate a) = true

private instance (i : Index) (a : N) : Decidable (squareRecord i a) := by
  unfold squareRecord
  infer_instance

private def swapMask (i j : Index) (b : N) : Prop :=
  (eightFourPairSwapMasks[i.val]! >>> (32 * j.val)).testBit (coordinate b) = true

private instance (i j : Index) (b : N) : Decidable (swapMask i j b) := by
  unfold swapMask
  infer_instance

private def swapRecord (r : Row) (p : ElementarySwapPosition (Fin 5)) (b : N) : Prop :=
  swapMask (eightFourRowBasis r p.val.1) (eightFourRowBasis r p.val.2) b ∧
    (eightFourRowBasis r p.val.1 = 0 → eightFourRowBasis r p.val.2 = 0 →
      ∀ i, eightFourMap (eightFourRowBasis r i) b = b)

private instance (r : Row) (p : ElementarySwapPosition (Fin 5)) (b : N) :
    Decidable (swapRecord r p b) := by
  unfold swapRecord
  infer_instance

set_option maxRecDepth 32768 in
private theorem squareRecord_iff (i : Index) : ∀ a,
    squareRecord i a ↔ eightFourMap i a = a ∧
      ∀ c, coordinate a ≤ coordinate (c * eightFourMap i c * a) := by
  fin_cases i <;> decide +kernel

private def kernelPoint (k : ℕ) : N :=
  Multiplicative.ofAdd ((↑(k / 4) : ZMod 8), (↑(k % 4) : ZMod 4))

private theorem coordinate_injective : Function.Injective coordinate :=
  (by decide +kernel : ∀ a b : N, coordinate a = coordinate b → a = b)

private def squareShapeCodes : Array ℕ := #[
  0, 1, 2, 3, 4, 4, 5, 5, 4, 1, 5, 6, 4, 4, 5, 5,
  2, 6, 2, 6, 7, 5, 5, 5, 8, 6, 9, 5, 10, 5, 5, 10,
  2, 6, 2, 6, 5, 11, 5, 5, 10, 6, 5, 3, 5, 11, 5, 5,
  12, 13, 12, 14, 10, 5, 5, 10, 9, 6, 8, 5, 7, 5, 5, 5
]

private def squareShape (i : Index) : Fin 15 := Fin.ofNat 15 squareShapeCodes[i.val]!

private def squareShapeCoordinates : Array (List ℕ) := #[
  [0, 1, 4, 5], [0, 2, 4, 6], [0, 1], [0, 2, 5, 7], [0, 4],
  [0], [0, 2], [0, 7], [0, 9], [0, 2, 9, 11],
  [0, 5], [0, 6], [0, 1, 16, 17], [0, 2, 16, 18], [0, 16]
]

private def squaresOfShape (s : Fin 15) : List N :=
  squareShapeCoordinates[s.val]!.map kernelPoint

private theorem mem_squaresOfShape_iff (i : Index) : ∀ a,
    a ∈ squaresOfShape (squareShape i) ↔ squareRecord i a := by
  fin_cases i <;> decide +kernel

private def coordinateMask (L : List ℕ) : ℕ := L.foldr (fun k m => 2 ^ k ||| m) 0

private theorem coordinateMask_testBit (L : List ℕ) (k : ℕ) :
    (coordinateMask L).testBit k = true ↔ k ∈ L := by
  induction L with
  | nil => simp [coordinateMask]
  | cons j L ih =>
    change (2 ^ j ||| coordinateMask L).testBit k = true ↔ k ∈ j :: L
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def computedDeviationMask (s : Fin 15) (j : Index) : ℕ :=
  coordinateMask ((squaresOfShape s).map (fun a => coordinate (eightFourMap j a * a⁻¹)))

-- Each packed row contains the deviation images of one square shape under all 64 actions.
private def deviationMaskRows : Array ℕ := #[
  0x4010001050400010504000101010001040401010401040101040401010101010400040104000105010004050100010105000005040000010500000501000001040401010104040104010401010101010004000100050005000500050001000101040401040401010401040101010101000500050004000100050005000100010400040101000405040001050100010101040401040104010404010101010101000104010004050100040501000101010000050500000401000005050000010105000005050000050400000101000001000500050005000500040001000100010000050500000505000004010000010100000005000000050000000500000001,
  0x4010401040104010101010101010101040000010400000101000001010000010401040104010401010101010101010104000001040000010100000101000001000500050005000500010001000100010004000100040001000100010001000100050005000500050001000100010001000400010004000100010001000100010401040104010401010101010101010100000401000004010000010100000101040104010401040101010101010101010000040100000401000001010000010100050005000500050001000100010001000000050000000500000001000000010005000500050005000100010001000100000005000000050000000100000001,
  0x4000001010000010400000101000001000400010001000100040001000100010000040100000101000004010000010100000005000000010000000500000001040000010100000104000001010000010004000100010001000400010001000100000401000001010000040100000101000000050000000100000005000000010400000101000001040000010100000100040001000100010004000100010001000004010000010100000401000001010000000500000001000000050000000104000001010000010400000101000001000400010001000100040001000100010000040100000101000004010000010100000005000000010000000500000001,
  0x10001000500050005000500010001000001010000040100000401000001010001000100050005000500050001000101000001040000010400000101000001010101010401040104010401010101010000000100000005000000050000000101010101040104010401040101010101000100010004000100040001000100010001000100050005000500050001000101000001040000010400000101000001000100010005000500050005000100010000010100000401000004010000010101010101040104010401040101010101000100010004000100040001000100010101010104010401040104010101010100000001000000050000000500000001,
  0x4000001040000010100000101000001040000010400000101000001010000010400000104000001010000010100000104000001040000010100000101000001000400010004000100010001000100010004000100040001000100010001000100040001000400010001000100010001000400010004000100010001000100010000040100000401000001010000010100000401000004010000010100000101000004010000040100000101000001010000040100000401000001010000010100000005000000050000000100000001000000050000000500000001000000010000000500000005000000010000000100000005000000050000000100000001,
  0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001,
  0x10001000100010001000100010001000000010000000100000001000000010001000100010001000100010001000100000001000000010000000100000001000100010001000100010001000100010000000100000001000000010000000100010001000100010001000100010001000000010000000100000001000000010001000100010001000100010001000100000001000000010000000100000001000100010001000100010001000100010000000100000001000000010000000100010001000100010001000100010001000000010000000100000001000000010001000100010001000100010001000100000001000000010000000100000001,
  0x1000000050000000500000001000001010000040100000401000001010001000100040001000400010001000101000001040000010400000101000001010000010400000104000001010000010000000100000005000000050000000100000101000004010000040100000101000100010004000100040001000100010001000100040001000400010001000101000001040000010400000101000001000000010000000500000005000000010000010100000401000004010000010100000101000004010000040100000101000100010004000100040001000100010100000104000001040000010100000100000001000000050000000500000001,
  0x401000001010000040100000101000000050000000100000005000000010400000101000001040000010100000100040001000100010004000100010001040000010100000104000001010000010004000100010001000400010001000100000401000001010000040100000101000000050000000100000005000000010000040100000101000004010000010100000005000000010000000500000001040000010100000104000001010000010004000100010001000400010001000104000001010000010400000101000001000400010001000100040001000100010000040100000101000004010000010100000005000000010000000500000001,
  0x4010401010101010401040101010101000000050000000100000005000000010401040101010101040104010101010100040001000100010004000100010001040104010101010104010401010101010004000100010001000400010001000104010401010101010401040101010101000000050000000100000005000000010401040101010101040104010101010100000005000000010000000500000001040104010101010104010401010101010004000100010001000400010001000104010401010101010401040101010101000400010001000100040001000100010401040101010101040104010101010100000005000000010000000500000001,
  0x10001000400010004000100010001000001010000040100000401000001010000000100000005000000050000000101000001040000010400000101000001000001010000040100000401000001010000000100000005000000050000000101000001040000010400000101000001000100010004000100040001000100010000000100000005000000050000000101000001040000010400000101000001000100010004000100040001000100010000010100000401000004010000010101000001040000010400000101000001000100010004000100040001000100010000010100000401000004010000010100000001000000050000000500000001,
  0x401000004010000010100000101040000010400000101000001010000010000040100000401000001010000010104000001040000010100000101000001000000050000000500000001000000010004000100040001000100010001000100000005000000050000000100000001000400010004000100010001000100010400000104000001010000010100000100000401000004010000010100000101040000010400000101000001010000010000040100000401000001010000010100040001000400010001000100010001000000050000000500000001000000010004000100040001000100010001000100000005000000050000000100000001,
  0x4000001010000010400000101000001000400010001000100040001000100010000040100000101000004010000010100000005000000010000000500000001040000010100000104000001010000010004000100010001000400010001000100000401000001010000040100000101000000050000000100000005000000010400000101000001040000010100000100040001000100010004000100010001000004010000010100000401000001010000000500000001000000050000000104000001010000010400000101000001000400010001000100040001000100010000040100000101000004010000010100000005000000010000000500000001,
  0x10001000100010001000100010001000000010000000100000001000000010001000100010001000100010001000100000001000000010000000100000001000100010001000100010001000100010000000100000001000000010000000100010001000100010001000100010001000000010000000100000001000000010001000100010001000100010001000100000001000000010000000100000001000100010001000100010001000100010000000100000001000000010000000100010001000100010001000100010001000000010000000100000001000000010001000100010001000100010001000100000001000000010000000100000001,
  0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
]

private def packedDeviationMask (s : Fin 15) (j : Index) : ℕ :=
  (deviationMaskRows[s.val]! >>> (32 * j.val)) &&& (2 ^ 32 - 1)

set_option maxRecDepth 32768 in
private theorem packedDeviationMask_checked (s : Fin 15) : ∀ j,
    packedDeviationMask s j = computedDeviationMask s j := by
  fin_cases s <;> decide +kernel

private def deviationMask (i j : Index) : ℕ := packedDeviationMask (squareShape i) j

private theorem deviationMask_testBit_iff (i j : Index) (z : N) :
    (deviationMask i j).testBit (coordinate z) = true ↔
      ∃ a, squareRecord i a ∧ eightFourMap j a * a⁻¹ = z := by
  rw [deviationMask, packedDeviationMask_checked, computedDeviationMask, coordinateMask_testBit, List.mem_map]
  exact exists_congr fun a => and_congr (mem_squaresOfShape_iff i a) coordinate_injective.eq_iff

private def markedSwapPairMasks : Array ℕ := #[
  0x1, 0x505050505050505, 0x303030303030301, 0x303030303030301, 0x0, 0x12010100120101, 0x0, 0x0,
  0x1f002f001f0001, 0xf000f000f0001, 0xf000f000f0001, 0xf000f000f0001, 0x0, 0x202002102020001, 0x0, 0x0,
  0xf0f00000001, 0x2f2f00000001, 0xf0f00000001, 0xf0f00000001, 0x212100000001, 0x0, 0x0, 0x0,
  0xf0f00000001, 0x2f2f00000001, 0xf0f00000001, 0xf0f00000001, 0x212100000001, 0x0, 0x0, 0x0,
  0x1, 0x1, 0x1, 0x1, 0x0, 0x1, 0x0, 0x0,
  0x1, 0x1, 0x1, 0x1, 0x0, 0x1, 0x0, 0x0,
  0x1, 0x1, 0x1, 0x1, 0x1, 0x0, 0x0, 0x0,
  0x1, 0x1, 0x1, 0x1, 0x1, 0x0, 0x0, 0x0
]

private def usedSwapPair (i j : Index) : Bool := markedSwapPairMasks[i.val]!.testBit j.val

set_option maxRecDepth 32768 in
private theorem rowSwapPair_used : ∀ (r : Row) (p : ElementarySwapPosition (Fin 5)),
    usedSwapPair (eightFourRowBasis r p.val.1) (eightFourRowBasis r p.val.2) = true := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem swapMask_lookup_iff (i : Index) : ∀ j, usedSwapPair i j = true → ∀ b,
    swapMask i j b ↔
      (deviationMask i j).testBit (coordinate (b * eightFourMap i b)) = true ∧
      (deviationMask j i).testBit (coordinate (b⁻¹ * eightFourMap j b⁻¹)) = true := by
  fin_cases i <;> decide +kernel

private theorem swapMask_iff (i j : Index) (hij : usedSwapPair i j = true) (b : N) :
    swapMask i j b ↔
      (∃ a, squareRecord i a ∧ eightFourMap j a * a⁻¹ = b * eightFourMap i b) ∧
      (∃ a, squareRecord j a ∧ eightFourMap i a * a⁻¹ = b⁻¹ * eightFourMap j b⁻¹) := by
  rw [swapMask_lookup_iff i j hij, deviationMask_testBit_iff, deviationMask_testBit_iff]

private theorem exists_normalized_square (α : MulAut N) (a : N) :
    ∃ c, ∀ d, coordinate (c * α c * a) ≤ coordinate (d * α d * (c * α c * a)) := by
  classical
  have h : ∃ n, ∃ c : N, coordinate (c * α c * a) = n := ⟨coordinate (1 * α 1 * a), 1, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec h
  refine ⟨c, fun d => ?_⟩
  rw [hc]
  refine Nat.find_min' h ⟨d * c, ?_⟩
  congr 1
  simp only [map_mul]
  ac_rfl

private theorem square_coefficient {P : Type} [Group P]
    (S : GroupExtension N P Q) (x : P) : ∃ a, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem swap_coefficient {P : Type} [Group P]
    (S : GroupExtension N P Q) (x y : P) : ∃ b, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem translate_square {P : Type} [Group P]
    (S : GroupExtension N P Q) (x : P) (c a : N) (ha : x ^ 2 = S.inl a) :
    (S.inl c * x) ^ 2 = S.inl (c * S.conjAct x c * a) := by
  have hx : x * S.inl c = S.inl (S.conjAct x c) * x := by
    rw [S.inl_conjAct_comm]
    group
  calc
    (S.inl c * x) ^ 2 = S.inl c * (x * S.inl c) * x := by rw [pow_two]; group
    _ = S.inl (c * S.conjAct x c) * x ^ 2 := by rw [hx, map_mul, pow_two]; group
    _ = S.inl (c * S.conjAct x c * a) := by simp only [ha, map_mul]

private def MarkedEightFourChart (r : Row) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P Q) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = eightFourAut (eightFourRowBasis r i)

private theorem normalized_chart (r : Row) (P : FiniteGrp.{0}) (hP : MarkedEightFourChart r P) :
    ∃ (S : GroupExtension N P Q) (y : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = eightFourAut (eightFourRowBasis r i)) ∧
      (∀ i, ∃ a : {z : N // squareRecord (eightFourRowBasis r i) z}, y i ^ 2 = S.inl a.val) ∧
      ∀ p : ElementarySwapPosition (Fin 5), ∃ b : {z : N // swapRecord r p z},
        y p.val.2 * y p.val.1 = S.inl b.val * (y p.val.1 * y p.val.2) := by
  classical
  obtain ⟨S, x, hbij, hact⟩ := hP
  choose s hs using fun i => square_coefficient S (x i)
  choose c hc using fun i => exists_normalized_square (eightFourAut (eightFourRowBasis r i)) (s i)
  let y (i : Fin 5) := S.inl (c i) * x i
  let a (i : Fin 5) : N := c i * eightFourMap (eightFourRowBasis r i) (c i) * s i
  have hqy (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    change S.rightHom (S.inl (c i) * x i) = S.rightHom (x i)
    rw [map_mul, S.rightHom_inl, one_mul]
  have hy (i : Fin 5) : S.conjAct (y i) = eightFourAut (eightFourRowBasis r i) := by
    simpa only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hqy i] using hact i
  have ha (i : Fin 5) : y i ^ 2 = S.inl (a i) := by
    change (S.inl (c i) * x i) ^ 2 =
      S.inl (c i * eightFourAut (eightFourRowBasis r i) (c i) * s i)
    rw [translate_square S (x i) (c i) (s i) (hs i), hact i]
  have hrecord (i : Fin 5) : squareRecord (eightFourRowBasis r i) (a i) := by
    apply (squareRecord_iff (eightFourRowBasis r i) (a i)).mpr
    have hf := fixed_square_of_active_lift S (y i) (a i) (ha i)
    rw [hy i] at hf
    exact ⟨hf, hc i⟩
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y hqy hbij, hy,
    fun i => ⟨⟨a i, hrecord i⟩, ha i⟩, ?_⟩
  intro p
  rcases p with ⟨⟨i, j⟩, hij⟩
  obtain ⟨b, hb⟩ := swap_coefficient S (y i) (y j)
  have hrev : y i * y j = S.inl b⁻¹ * (y j * y i) := by
    calc
      _ = (S.inl b⁻¹ * S.inl b) * (y i * y j) := by
        rw [← map_mul S.inl b⁻¹ b, inv_mul_cancel, map_one, one_mul]
      _ = S.inl b⁻¹ * (S.inl b * (y i * y j)) := mul_assoc _ _ _
      _ = _ := congrArg (S.inl b⁻¹ * ·) hb.symm
  have hfirst := extension_square_norm_deviation_of_swap S (y i) (y j) (a i) b (ha i) hb
  have hsecond := extension_square_norm_deviation_of_swap S (y j) (y i) (a j) b⁻¹ (ha j) hrev
  rw [hy, hy] at hfirst hsecond
  have hpair := rowSwapPair_used r ⟨⟨i, j⟩, hij⟩
  refine ⟨⟨b, ⟨(swapMask_iff _ _ hpair b).mpr
    ⟨⟨a i, hrecord i, hfirst⟩, ⟨a j, hrecord j, hsecond⟩⟩, ?_⟩⟩, hb⟩
  intro hi hj k
  have hi' : S.conjAct (y i) = 1 := by simpa only [hi, eightFourAut_zero] using hy i
  have hj' : S.conjAct (y j) = 1 := by simpa only [hj, eightFourAut_zero] using hy j
  have hf := fixed_swap_of_passive_lifts S (y k) (y i) (y j) hi' hj' b hb
  rwa [hy] at hf

private def chartBudget (r : Row) : ℕ :=
  (∏ i : Fin 5, Fintype.card {z : N // squareRecord (eightFourRowBasis r i) z}) *
    ∏ p : ElementarySwapPosition (Fin 5), Fintype.card {z : N // swapRecord r p z}

set_option maxRecDepth 131072 in
set_option maxHeartbeats 10000000 in
private theorem chartBudget_checked : ∀ r : Row, chartBudget r = eightFourImageBudgets[r.val]! := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private theorem marked_eight_four_chart_le (r : Row) :
    gWith (MarkedEightFourChart r) 1024 ≤ eightFourImageBudgets[r.val]! := by
  have h := gWith_elementary_extension_chart_le (MarkedEightFourChart r) 1024
    (fun i => eightFourAut (eightFourRowBasis r i))
    (fun i => {a : N | squareRecord (eightFourRowBasis r i) a})
    (fun p => {b : N | swapRecord r p b})
    (fun P _ hP => normalized_chart r P hP)
  refine h.trans_eq ((?_ : _ = chartBudget r).trans (chartBudget_checked r))
  unfold chartBudget
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_eq_fintype_card
  · apply Finset.prod_congr rfl
    intro p _
    exact Nat.card_eq_fintype_card

/-- The rank-five groups of order 1024 with Frattini subgroup isomorphic
to the direct product of cyclic groups of orders eight and four. -/
def RankFiveEightFourFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty (frattini P ≃* EightFourKernel)

/-- The mixed abelian kernel has at most 24,431,439,118,336 classes. -/
theorem order1024_rank_five_eight_four_frattini_le :
    gWith RankFiveEightFourFrattini 1024 ≤ 24431439118336 := by
  have hc := Higman.gWith_le_sum_of_order_cover MarkedEightFourChart
    (P := RankFiveEightFourFrattini) (n := 1024) (by
      rintro P hP ⟨hr, hK⟩
      exact rank_five_eight_four_action_chart_cover P hP hr hK)
  exact hc.trans ((Finset.sum_le_sum fun r _ => marked_eight_four_chart_le r).trans
    (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_five_eight_four_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_five_eight_four_frattini_le
