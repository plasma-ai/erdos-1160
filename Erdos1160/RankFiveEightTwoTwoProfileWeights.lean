module

public import Erdos1160.RankFiveEightTwoTwoProfileMarking
import all Erdos1160.EightTwoTwoKernelCoordinates
import Erdos1160.EightTwoTwoPackedNormDataCheck
import Erdos1160.BinaryPermutationSquareProfile
import Mathlib.Tactic.FinCases

/-!
# Weights for the marked rank-five Frattini profiles
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N" => EightTwoTwoKernel

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × MixedSixteenPlane))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × MixedSixteenPlane))

private abbrev TopIndex := (r : Fin 5) × Fin (eightTwoTwoTopProfileCount r)
private abbrev ShearIndex := {j : (r : Fin 6) × Fin (eightTwoTwoShearProfileCount r) //
  2 ^ 16 ≤ (eightTwoTwoShearProfile j.1 j.2).mask}

private def topChart (j : TopIndex) : FiniteGrp.{0} → Prop :=
  RankFiveEightTwoTwoMarkedChart (fun i => eightTwoTwoTopAut ((eightTwoTwoTopProfile j.1 j.2).action i))

private def shearChart (j : ShearIndex) : FiniteGrp.{0} → Prop :=
  RankFiveEightTwoTwoMarkedChart (fun i =>
    eightTwoTwoShearAut ((eightTwoTwoShearProfile j.val.1 j.val.2).action i))

private def topBound (j : TopIndex) : ℕ := 2 ^ (eightTwoTwoTopProfile j.1 j.2).chartExponent
private def shearBound (j : ShearIndex) : ℕ := 2 ^ (eightTwoTwoShearProfile j.val.1 j.val.2).chartExponent

private theorem card_filter_kernel_codes (p : ℕ → Bool) :
    Nat.card {x : Fin 32 // p x.val = true} = ((List.range 32).filter p).length := by
  have hlist : (List.finRange 32).map Fin.val = List.range 32 := by decide +kernel
  rw [← hlist, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  exact (BinaryPermutationChart.countP_points_eq_card (n := 5) (fun x => p x.val)).symm

private theorem packedSquareRep_iff (s : Bool) (a : ℕ) (f : N → N)
    (hf : ∀ x, eightTwoTwoSquareKey (f x) = eightTwoTwoPackedKernelAction s a (eightTwoTwoSquareKey x))
    (x : N) :
    EightTwoTwoSquareRep f x ↔
      eightTwoTwoPackedNormalizedSquare s a (eightTwoTwoSquareKey x) = true := by
  have hshift (y : N) : eightTwoTwoSquareKey (y * f y * x) =
      eightTwoTwoPackedKernelAdd (eightTwoTwoSquareKey x)
        (eightTwoTwoPackedNorm s a (eightTwoTwoSquareKey y)) := by
    rw [squareKey_mul, squareKey_mul, hf, eightTwoTwoPackedNorm, packedAdd_comm]
  simp only [EightTwoTwoSquareRep, eightTwoTwoPackedNormalizedSquare, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨(hf x).symm.trans (congrArg eightTwoTwoSquareKey hx), fun z hz => ?_⟩
    let y := kernelCoordinates.symm ⟨z, List.mem_range.mp hz⟩
    have hy : eightTwoTwoSquareKey y = z := congrArg Fin.val (kernelCoordinates.apply_symm_apply _)
    have hm := hmin y
    rwa [hshift, hy] at hm
  · rintro ⟨hx, hmin⟩
    refine ⟨squareKey_injective ((hf x).trans hx), fun y => ?_⟩
    rw [hshift]
    exact hmin _ (List.mem_range.mpr (squareKey_lt y))

private theorem packedSquareRep_card (s : Bool) (a : ℕ) (f : N → N)
    (hf : ∀ x, eightTwoTwoSquareKey (f x) = eightTwoTwoPackedKernelAction s a (eightTwoTwoSquareKey x)) :
    Nat.card {x : N // EightTwoTwoSquareRep f x} = eightTwoTwoPackedSquareCard s a := by
  rw [eightTwoTwoPackedSquareCard, ← card_filter_kernel_codes]
  exact Nat.card_congr (kernelCoordinates.subtypeEquiv (packedSquareRep_iff s a f hf))

private theorem packedSwapKernel_card (s : Bool) (a b : ℕ) (f g : N → N)
    (hf : ∀ x, eightTwoTwoSquareKey (f x) = eightTwoTwoPackedKernelAction s a (eightTwoTwoSquareKey x))
    (hg : ∀ x, eightTwoTwoSquareKey (g x) = eightTwoTwoPackedKernelAction s b (eightTwoTwoSquareKey x))
    (m m' : ℕ)
    (hm : ∀ x : Fin 32, m.testBit x.val = decide (eightTwoTwoPackedNorm s a x.val = 0))
    (hm' : ∀ x : Fin 32, m'.testBit x.val = decide (eightTwoTwoPackedNorm s b x.val = 0)) :
    Nat.card {x : N // EightTwoTwoSwapKernel f g x} = eightTwoTwoPackedKernelPopulation (m &&& m') := by
  rw [eightTwoTwoPackedKernelPopulation, ← card_filter_kernel_codes]
  apply Nat.card_congr (kernelCoordinates.subtypeEquiv ?_)
  intro x
  have hnorm (j : ℕ) (u : N → N)
      (hu : ∀ z, eightTwoTwoSquareKey (u z) = eightTwoTwoPackedKernelAction s j (eightTwoTwoSquareKey z)) :
      x * u x = 1 ↔ eightTwoTwoPackedNorm s j (eightTwoTwoSquareKey x) = 0 := by
    rw [← squareKey_injective.eq_iff, squareKey_mul, hu]
    rfl
  change EightTwoTwoSwapKernel f g x ↔ (m &&& m').testBit (packKernel x).val = true
  rw [EightTwoTwoSwapKernel, Nat.testBit_and, Bool.and_eq_true, hm, hm',
    decide_eq_true_eq, decide_eq_true_eq, hnorm a f hf, hnorm b g hg]
  rfl

private theorem topSquareCard (a : Fin 16) :
    Nat.card {s : N // EightTwoTwoSquareRep (eightTwoTwoTopAut a) s} =
      eightTwoTwoTopSquareCaps[a.val]! :=
  (packedSquareRep_card false a.val (eightTwoTwoTopMap a) (topActionKey a)).trans
    (eightTwoTwo_top_square_card a)

private theorem shearSquareCard (a : Fin 32) :
    Nat.card {s : N // EightTwoTwoSquareRep (eightTwoTwoShearAut a) s} =
      eightTwoTwoShearSquareCaps[a.val]! :=
  (packedSquareRep_card true a.val (eightTwoTwoShearMap a) (shearActionKey a)).trans
    (eightTwoTwo_shear_square_card a)

private theorem topSwapCard (a b : Fin 16) :
    Nat.card {z : N // EightTwoTwoSwapKernel (eightTwoTwoTopAut a) (eightTwoTwoTopAut b) z} =
      eightTwoTwoPackedSwapCard eightTwoTwoTopNormKernels a.val b.val :=
  packedSwapKernel_card false a.val b.val (eightTwoTwoTopMap a) (eightTwoTwoTopMap b)
    (topActionKey a) (topActionKey b) _ _ (eightTwoTwo_top_norm_kernel a)
    (eightTwoTwo_top_norm_kernel b)

private theorem shearSwapCard (a b : Fin 32) :
    Nat.card {z : N // EightTwoTwoSwapKernel (eightTwoTwoShearAut a) (eightTwoTwoShearAut b) z} =
      eightTwoTwoPackedSwapCard eightTwoTwoShearNormKernels a.val b.val :=
  packedSwapKernel_card true a.val b.val (eightTwoTwoShearMap a) (eightTwoTwoShearMap b)
    (shearActionKey a) (shearActionKey b) _ _ (eightTwoTwo_shear_norm_kernel a)
    (eightTwoTwo_shear_norm_kernel b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem topRowWeight : ∀ j : TopIndex,
    let row := eightTwoTwoTopProfile j.1 j.2
    (∏ i : Fin 5, eightTwoTwoTopSquareCaps[(row.action i).val]!) *
      (∏ p : ElementarySwapPosition (Fin 5),
        eightTwoTwoPackedSwapCard eightTwoTwoTopNormKernels
          (row.action p.val.1).val (row.action p.val.2).val) = topBound j := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem shearRowWeightAt (r : Fin 6) :
    ∀ j : Fin (eightTwoTwoShearProfileCount r),
      let row := eightTwoTwoShearProfile r j
      (∏ i : Fin 5, eightTwoTwoShearSquareCaps[(row.action i).val]!) *
        (∏ p : ElementarySwapPosition (Fin 5),
          eightTwoTwoPackedSwapCard eightTwoTwoShearNormKernels
            (row.action p.val.1).val (row.action p.val.2).val) = 2 ^ row.chartExponent := by
  fin_cases r <;> decide +kernel

private theorem shearRowWeight (j : ShearIndex) :
    let row := eightTwoTwoShearProfile j.val.1 j.val.2
    (∏ i : Fin 5, eightTwoTwoShearSquareCaps[(row.action i).val]!) *
      (∏ p : ElementarySwapPosition (Fin 5),
        eightTwoTwoPackedSwapCard eightTwoTwoShearNormKernels
          (row.action p.val.1).val (row.action p.val.2).val) = shearBound j :=
  shearRowWeightAt j.val.1 j.val.2

private theorem topChart_le (j : TopIndex) : gWith (topChart j) 1024 ≤ topBound j := by
  have h := gWith_rankFiveEightTwoTwo_markedChart_le
    (fun i => eightTwoTwoTopAut ((eightTwoTwoTopProfile j.1 j.2).action i))
  simpa only [topChart, topSquareCard, topSwapCard, topRowWeight] using h

private theorem shearChart_le (j : ShearIndex) : gWith (shearChart j) 1024 ≤ shearBound j := by
  have h := gWith_rankFiveEightTwoTwo_markedChart_le
    (fun i => eightTwoTwoShearAut ((eightTwoTwoShearProfile j.val.1 j.val.2).action i))
  simpa only [shearChart, shearSquareCard, shearSwapCard, shearRowWeight] using h

end Erdos1160
