module

public import Erdos1160.HigmanNoncentralEightFullActionIntrinsic
public import Erdos1160.HigmanNoncentralThirdLayerEightAbelianReconstruction
public import Erdos1160.HigmanNoncentralThirdLayerEightAbelianEffective

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The full-action order-eight profile with an abelian second layer. -/
def HasNoncentralThirdLayerOrderEightFullActionAbelian (G : FiniteGrp.{0}) : Prop :=
  HasNoncentralThirdLayerOrderEightFullAction G ∧ IsMulCommutative (SecondLayer G)

/-- In the abelian branch, the chart supplies the two additional recovered
bottom bits for every strict pair in the conjugation kernel. -/
theorem noncentralThirdLayerOrderEightFullAction_abelian_chart_cover (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralThirdLayerOrderEightFullActionAbelian G) :
    ∃ d k s : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ s ≤ d - 2 ∧
      HasFullActionAbelianNoncentralEightChart d k s G := by
  obtain ⟨d, k, p, s, hdk, hd, _, hsd, _, hp₀, c, T, hc, hy, hz, hzinj⟩ :=
    noncentralThirdLayerOrderEightFullAction_chart_cover G hG h.1
  have h0 := hp₀.mpr h.2
  subst p
  have hR (r s : SecondLayer G) : Commute (r : G) (s : G) :=
    congrArg Subtype.val (isMulCommutative_iff.mp h.2 r s)
  have hinner (i : Fin d) (hi : 2 ≤ i.val) (j : Fin k) (b : Fin 2) : c.action i j b.succ = 0 := by
    have he := hc.2.2.2 i j b.succ hi (by omega)
    have hn : (b.succ : Fin 3).val ≠ 0 := Nat.succ_ne_zero _
    simpa only [hn, false_and, ite_false] using he
  refine ⟨d, k, s, hdk, hd, hsd, c, ⟨hc, ?_⟩, ⟨T⟩⟩
  exact noncentralEightStrictBit_of_chart T hR hy hz hzinj hinner hc.1

/-- The abelian second-layer branch fits the effective tail after the two
bottom bits on each strict pair have been recovered. -/
theorem gWith_noncentralThirdLayerOrderEightFullActionAbelian_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralThirdLayerOrderEightFullActionAbelian (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) :=
  gWith_fullActionAbelianNoncentralEightChartCover_le_effective n hn _
    (fun G hG h => noncentralThirdLayerOrderEightFullAction_abelian_chart_cover G hG h)

/-- Both second-layer cases of the full-action order-eight profile fit
the effective tail. -/
theorem gWith_noncentralThirdLayerOrderEightFullAction_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralThirdLayerOrderEightFullAction (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 9) := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasNoncentralThirdLayerOrderEightFullActionNonabelian, HasNoncentralThirdLayerOrderEightFullActionAbelian]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := HasNoncentralThirdLayerOrderEightFullAction)
    (fun G _ h => by
      by_cases hR : IsMulCommutative (SecondLayer G)
      · exact ⟨1, h, hR⟩
      · exact ⟨0, h, hR⟩)
  let A := higmanExponent (n + 1) - n - 10
  have hb (i : Fin 2) : (gWith (Q i) (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ A := by
    fin_cases i
    · exact gWith_noncentralThirdLayerOrderEightFullActionNonabelian_le_effective n hn
    · exact gWith_noncentralThirdLayerOrderEightFullActionAbelian_le_effective n hn
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin 2, (2 : ℝ) ^ A := Finset.sum_le_sum fun i _ => hb i
    _ = 2 * (2 : ℝ) ^ A := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [show higmanExponent (n + 1) - (n : ℝ) - 9 = 1 + A by dsimp [A]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullAction_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullAction_le_effective
