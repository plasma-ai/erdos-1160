module

public import Erdos1160.RankFiveMixedSixteenActionRange
public import Erdos1160.ElementaryExtensionChartCount

/-!
# Square and swap records for mixed abelian Frattini kernels
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local instance mixedSixteenDataFintype : Fintype MixedAbelianKernelSixteen :=
  inferInstanceAs (Fintype (ZMod 8 × ZMod 2))
local instance mixedSixteenDataDecidableEq : DecidableEq MixedAbelianKernelSixteen :=
  inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

/-- A padded basis for each nontrivial action image, with the first action
chosen to keep the normalized swaps small. -/
def mixedSixteenChartRow (j : Fin 15) : Fin 5 → Fin 16 :=
  ![![2, 0, 0, 0, 0], ![4, 0, 0, 0, 0], ![6, 0, 0, 0, 0], ![8, 0, 0, 0, 0],
    ![10, 0, 0, 0, 0], ![12, 0, 0, 0, 0], ![14, 0, 0, 0, 0], ![4, 2, 0, 0, 0],
    ![2, 8, 0, 0, 0], ![14, 2, 0, 0, 0], ![4, 8, 0, 0, 0], ![4, 10, 0, 0, 0],
    ![6, 8, 0, 0, 0], ![6, 10, 0, 0, 0], ![4, 2, 8, 0, 0]] j

def mixedSixteenChartRank (j : Fin 15) : ℕ :=
  if j.val < 7 then 1 else if j.val < 14 then 2 else 3

theorem mixedSixteenChartRow_even : ∀ (j : Fin 15) (i : Fin 5),
    (mixedSixteenChartRow j i).val % 2 = 0 := by
  decide +kernel

theorem mixedSixteenChartRow_passive : ∀ (j : Fin 15) (i : Fin 5),
    mixedSixteenChartRank j ≤ i.val → mixedSixteenChartRow j i = 0 := by
  decide +kernel

theorem mixedSixteenChartRank_pos (j : Fin 15) : 0 < mixedSixteenChartRank j :=
  (by decide +kernel : ∀ k : Fin 15, 0 < mixedSixteenChartRank k) j

private abbrev Kernel := MixedAbelianKernelSixteen

private def squareCoordinateLimit (i : Fin 16) : ℕ :=
  if i.val / 4 % 2 = 0 then 2 else if i = 12 then 8 else 4

private def swapCoordinateLimit (i : Fin 16) : ℕ :=
  if i.val / 4 % 2 = 0 then 4 else 2

private theorem mixedSixteen_square_normalization :
    ∀ (i : Fin 16) (a : Kernel), i.val % 2 = 0 →
      ∃ c : Kernel, (c * mixedSixteenMap i c * a).toAdd.1.val < squareCoordinateLimit i := by
  decide +kernel

private theorem mixedSixteen_swap_normalization :
    ∀ (j : Fin 15) (a : Kernel), ∃ c : Kernel,
      (c * (mixedSixteenMap (mixedSixteenChartRow j 0) c)⁻¹ * a).toAdd.1.val <
        swapCoordinateLimit (mixedSixteenChartRow j 0) := by
  decide +kernel

private abbrev activeIn (j : Fin 15) (i : Fin 5) : Prop := i.val < mixedSixteenChartRank j

private def activePassiveSwap (j : Fin 15) (i : Fin 5) (b : Kernel) : Prop :=
  b * mixedSixteenMap (mixedSixteenChartRow j i) b = 1 ∧
    (i = 0 → b.toAdd.1.val < swapCoordinateLimit (mixedSixteenChartRow j i))

private instance (j : Fin 15) (i : Fin 5) (b : Kernel) :
    Decidable (activePassiveSwap j i b) := by
  unfold activePassiveSwap
  infer_instance

private def mixedSixteenSquareData (j : Fin 15) (i : Fin 5) (a : Kernel) : Prop :=
  if activeIn j i then
    mixedSixteenMap (mixedSixteenChartRow j i) a = a ∧
      a.toAdd.1.val < squareCoordinateLimit (mixedSixteenChartRow j i)
  else
    ∀ k : Fin 5, activeIn j k → ∃ b : Kernel, activePassiveSwap j k b ∧
      mixedSixteenMap (mixedSixteenChartRow j k) a * a⁻¹ * b ^ 2 = 1

private instance (j : Fin 15) (i : Fin 5) (a : Kernel) :
    Decidable (mixedSixteenSquareData j i a) := by
  unfold mixedSixteenSquareData
  infer_instance

private def mixedSixteenSwapData (j : Fin 15) (p : ElementarySwapPosition (Fin 5)) (b : Kernel) :
    Prop :=
  if activeIn j p.val.1 then
    if activeIn j p.val.2 then True else activePassiveSwap j p.val.1 b
  else
    ∀ k : Fin 5, activeIn j k → mixedSixteenMap (mixedSixteenChartRow j k) b = b

private instance (j : Fin 15) (p : ElementarySwapPosition (Fin 5)) (b : Kernel) :
    Decidable (mixedSixteenSwapData j p b) := by
  unfold mixedSixteenSwapData
  infer_instance

/-- Number of candidate records in each normalized chart. -/
private def mixedSixteenChartBudget (j : Fin 15) : ℕ :=
  (∏ i : Fin 5, Fintype.card {a : Kernel // mixedSixteenSquareData j i a}) *
    (∏ p : ElementarySwapPosition (Fin 5), Fintype.card {b : Kernel // mixedSixteenSwapData j p b})

/-- The sum of the fifteen marked chart budgets fits the order-512 allocation. -/
private theorem mixedSixteenChartBudget_sum_le : (∑ j : Fin 15, mixedSixteenChartBudget j) ≤ 2 ^ 41 := by
  decide +kernel

end Erdos1160
