module

public import Erdos1160.Order1512LinearCharts

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Perm

/-!
# Point pair stabilizers in the three degree-36 charts
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

local notation "Ambient" => Perm Order1512Points
local notation "Linear" => Perm (Fin 5) × (ZMod 7)ˣ

/-- The linear part of the marked point stabilizer in each of the three charts. -/
def order1512ChartComplement (i : Fin 3) : Subgroup Linear :=
  if i = 0 then order1512LinearChartSwap else
    if i = 1 then order1512LinearChartSwapCycle else order1512LinearChartSplit

/-- The generator of each linear complement in block coordinates. -/
def order1512ChartLinearSource (i : Fin 3) : Linear :=
  if i = 0 then (swap 0 1, order1512ScalarGenerator) else
    if i = 1 then (swap 0 1 * (swap 2 3 * swap 3 4), order1512ScalarGenerator) else
      (swap 0 1 * swap 2 3, order1512ScalarGenerator ^ 2)

/-- The permutation inducing the linear complement generator. -/
def order1512ChartLinearGenerator (i : Fin 3) : Ambient :=
  order1512BlockLinearHom (order1512ChartLinearSource i)

/-- The marked point stabilizer in each chart. -/
def order1512ChartStabilizer (i : Fin 3) : Subgroup Ambient :=
  zpowers order1512SevenShift ⊔ (order1512ChartComplement i).map order1512BlockLinearHom

/-- The length of the orbit of a block under the linear generator. -/
def order1512ChartBlockLength (i : Fin 3) (j : Fin 5) : ℕ :=
  if i = 0 then
    if j.val < 2 then 2 else 1
  else if i = 1 then
    if j.val < 2 then 2 else 3
  else if j.val < 4 then 2 else 1

/-- The stabilizer of the marked point and the zero point in the specified block. -/
def order1512ChartPairStabilizer (i : Fin 3) (j : Fin 5) : Subgroup Ambient :=
  order1512ChartStabilizer i ⊓ stabilizer Ambient (some (j, 0) : Order1512Points)

theorem order1512ChartStabilizer_eq_sup_zpowers (i : Fin 3) :
    order1512ChartStabilizer i =
      zpowers order1512SevenShift ⊔ zpowers (order1512ChartLinearGenerator i) := by
  unfold order1512ChartStabilizer order1512ChartComplement order1512ChartLinearGenerator
    order1512ChartLinearSource
  split_ifs <;> simp only [order1512LinearChartSwap, order1512LinearChartSwapCycle,
    order1512LinearChartSplit, MonoidHom.map_zpowers]

theorem order1512ChartStabilizer_fixes_none (i : Fin 3) {g : Ambient}
    (hg : g ∈ order1512ChartStabilizer i) : g none = none := by
  have h : order1512ChartStabilizer i ≤ stabilizer Ambient (none : Order1512Points) := by
    rw [order1512ChartStabilizer_eq_sup_zpowers, sup_le_iff, zpowers_le, zpowers_le]
    exact ⟨mem_stabilizer_iff.mpr order1512SevenShift_none,
      mem_stabilizer_iff.mpr (order1512BlockLinearHom_none _)⟩
  exact mem_stabilizer_iff.mp (h hg)

private theorem chart_source_order_six (i : Fin 3) :
    orderOf (order1512ChartLinearSource i) = 6 := by
  have hpow : ∀ c : Fin 3, order1512ChartLinearSource c ^ 6 = 1 := by decide +kernel
  have hsmall : ∀ (c : Fin 3) (n : Fin 6),
      0 < n.val → order1512ChartLinearSource c ^ n.val ≠ 1 := by
    decide +kernel
  exact (orderOf_eq_iff (by decide : 0 < 6)).mpr
    ⟨hpow i, fun n hn hpos => hsmall i ⟨n, hn⟩ hpos⟩

theorem order1512ChartLinearGenerator_order (i : Fin 3) :
    orderOf (order1512ChartLinearGenerator i) = 6 :=
  (orderOf_injective order1512BlockLinearHom order1512BlockLinearHom_injective _).trans
    (chart_source_order_six i)

private theorem chartBlockLength_lt_six (i : Fin 3) (j : Fin 5) :
    order1512ChartBlockLength i j < 6 := by
  have h : ∀ (c : Fin 3) (b : Fin 5), order1512ChartBlockLength c b < 6 := by decide +kernel
  exact h i j

private theorem chartBlockLength_ne_zero (i : Fin 3) (j : Fin 5) :
    order1512ChartBlockLength i j ≠ 0 := by
  have h : ∀ (c : Fin 3) (b : Fin 5), order1512ChartBlockLength c b ≠ 0 := by decide +kernel
  exact h i j

private theorem chartBlockLength_dvd_six (i : Fin 3) (j : Fin 5) :
    order1512ChartBlockLength i j ∣ 6 := by
  have h : ∀ (c : Fin 3) (b : Fin 5), order1512ChartBlockLength c b ∣ 6 := by decide +kernel
  exact h i j

private theorem chart_block_fix_iff_dvd (i : Fin 3) (j : Fin 5) (n : Fin 6) :
    ((order1512ChartLinearSource i).1 ^ n.val) j = j ↔ order1512ChartBlockLength i j ∣ n.val := by
  have h : ∀ (c : Fin 3) (b : Fin 5) (m : Fin 6),
      ((order1512ChartLinearSource c).1 ^ m.val) b = b ↔
        order1512ChartBlockLength c b ∣ m.val := by
    decide +kernel
  exact h i j n

private theorem chart_linear_pow_some_zero (i : Fin 3) (j : Fin 5) (n : ℕ) :
    (order1512ChartLinearGenerator i ^ n) (some (j, 0)) =
      some (((order1512ChartLinearSource i).1 ^ n) j, 0) := by
  rw [order1512ChartLinearGenerator, ← map_pow, order1512BlockLinearHom_some, mul_zero]
  have h := map_pow (MonoidHom.fst (Perm (Fin 5)) ((ZMod 7)ˣ)) (order1512ChartLinearSource i) n
  change (order1512ChartLinearSource i ^ n).1 = (order1512ChartLinearSource i).1 ^ n at h
  rw [h]

private theorem chart_shift_pow_some_zero (n : Fin 7) (j : Fin 5) :
    (order1512SevenShift ^ n.val) (some (j, 0)) = some (j, (n.val : ZMod 7)) := by
  have h : ∀ (m : Fin 7) (b : Fin 5),
      (order1512SevenShift ^ m.val) (some (b, 0)) = some (b, (m.val : ZMod 7)) := by
    decide +kernel
  exact h n j

private theorem chart_shift_exponent_zero (n : Fin 7) :
    (n.val : ZMod 7) = 0 → n.val = 0 := by
  have h : ∀ m : Fin 7, (m.val : ZMod 7) = 0 → m.val = 0 := by decide +kernel
  exact h n

set_option maxHeartbeats 1000000 in
private theorem chart_generator_normalizes_shift (i : Fin 3) :
    order1512ChartLinearGenerator i ∈ normalizer (zpowers order1512SevenShift : Set Ambient) := by
  let g := order1512ChartLinearGenerator i
  let m : ℕ := if i = 2 then 2 else 3
  have h : ∀ c : Fin 3,
      order1512ChartLinearGenerator c * order1512SevenShift =
        order1512SevenShift ^ (if c = 2 then (2 : ℕ) else 3) *
          order1512ChartLinearGenerator c := by
    decide +kernel
  have hconj : MulAut.conj g order1512SevenShift = order1512SevenShift ^ m := by
    rw [MulAut.conj_apply, h i, mul_assoc, mul_inv_cancel, mul_one]
  apply Subgroup.mem_normalizer_fintype
  rintro a ⟨n, rfl⟩
  change (MulAut.conj g) (order1512SevenShift ^ n) ∈ zpowers order1512SevenShift
  rw [map_zpow, hconj]
  exact zpow_mem (pow_mem (mem_zpowers _) _) _

/-- Each point pair stabilizer is generated by the first power that fixes its block. -/
theorem order1512ChartPairStabilizer_eq_zpowers (i : Fin 3) (j : Fin 5) :
    order1512ChartPairStabilizer i j =
      zpowers (order1512ChartLinearGenerator i ^ order1512ChartBlockLength i j) := by
  apply le_antisymm
  · intro g hg
    have hfix : g (some (j, 0)) = some (j, 0) := mem_stabilizer_iff.mp hg.2
    have hgN : g ∈ order1512ChartStabilizer i := hg.1
    rw [order1512ChartStabilizer_eq_sup_zpowers] at hgN
    have hnormal : zpowers (order1512ChartLinearGenerator i) ≤
        normalizer (zpowers order1512SevenShift : Set Ambient) :=
      zpowers_le.mpr (chart_generator_normalizes_shift i)
    change g ∈ (↑(zpowers order1512SevenShift ⊔ zpowers (order1512ChartLinearGenerator i)) :
      Set Ambient) at hgN
    rw [coe_mul_of_right_le_normalizer_left _ _ hnormal] at hgN
    obtain ⟨a, ha, b, hb, rfl⟩ := hgN
    change a ∈ zpowers order1512SevenShift at ha
    change b ∈ zpowers (order1512ChartLinearGenerator i) at hb
    rw [mem_zpowers_iff_mem_range_orderOf, order1512SevenShift_order] at ha
    rw [mem_zpowers_iff_mem_range_orderOf, order1512ChartLinearGenerator_order] at hb
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    let m₀ : Fin 7 := ⟨m, Finset.mem_range.mp hm⟩
    let n₀ : Fin 6 := ⟨n, Finset.mem_range.mp hn⟩
    rw [Perm.mul_apply, chart_linear_pow_some_zero, chart_shift_pow_some_zero m₀] at hfix
    have hcoords := Option.some.inj hfix
    have hm0 : m = 0 := chart_shift_exponent_zero m₀ (congrArg Prod.snd hcoords)
    have hblock : order1512ChartBlockLength i j ∣ n :=
      (chart_block_fix_iff_dvd i j n₀).mp (congrArg Prod.fst hcoords)
    obtain ⟨t, ht⟩ := hblock
    change order1512SevenShift ^ m * order1512ChartLinearGenerator i ^ n ∈ _
    rw [hm0, pow_zero, one_mul, ht, pow_mul]
    exact pow_mem (mem_zpowers _) _
  · apply zpowers_le.mpr
    refine ⟨?_, ?_⟩
    · show _ ∈ order1512ChartStabilizer i
      rw [order1512ChartStabilizer_eq_sup_zpowers]
      have hle : zpowers (order1512ChartLinearGenerator i) ≤
          zpowers order1512SevenShift ⊔ zpowers (order1512ChartLinearGenerator i) := le_sup_right
      exact hle (pow_mem (mem_zpowers _) _)
    · apply mem_stabilizer_iff.mpr
      change (order1512ChartLinearGenerator i ^ order1512ChartBlockLength i j)
        (some (j, 0)) = some (j, 0)
      rw [chart_linear_pow_some_zero]
      let n : Fin 6 := ⟨order1512ChartBlockLength i j, chartBlockLength_lt_six i j⟩
      have h := (chart_block_fix_iff_dvd i j n).mpr (dvd_refl _)
      exact congrArg (fun b => some (b, (0 : ZMod 7))) h

/-- An orbit of length k among the blocks leaves a point pair stabilizer of order 6 / k. -/
theorem card_order1512ChartPairStabilizer (i : Fin 3) (j : Fin 5) :
    Nat.card (order1512ChartPairStabilizer i j) = 6 / order1512ChartBlockLength i j := by
  have hd : order1512ChartBlockLength i j ∣ orderOf (order1512ChartLinearGenerator i) := by
    rw [order1512ChartLinearGenerator_order]
    exact chartBlockLength_dvd_six i j
  rw [order1512ChartPairStabilizer_eq_zpowers, Nat.card_zpowers,
    orderOf_pow_of_dvd (chartBlockLength_ne_zero i j) hd, order1512ChartLinearGenerator_order]

end Erdos1160
