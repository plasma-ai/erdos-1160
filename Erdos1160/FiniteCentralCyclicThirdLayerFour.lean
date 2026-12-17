module

public import Erdos1160.FiniteCentralElementaryThirdLayerFour
public import Erdos1160.HigmanCentralCyclicThirdLayerFourTail
public import Erdos1160.HigmanCentralThirdLayerFourProfiles
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Finite counts for central cyclic third layers of order four

The low-rank charts use the square-parity saving. The higher ranks use the
diagonal Jacobi bound. Sum these counts at the actual finite row exponents.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The common exponent of the individual high- and low-rank cyclic charts. -/
def centralCyclicThirdLayerFourProfileExponent (n d : ℕ) : ℕ :=
  let k := n - d - 2
  let E := (k + 2) * (d * (d + 1) / 2) + 2 * k
  max (E - (d.choose 3 - (d - 3).choose 3)) (E - (d - 2) ^ 2)

/-- The largest exponent over the finite set of generator ranks. -/
noncomputable def centralCyclicThirdLayerFourFiniteMaximum (n : ℕ) : ℕ :=
  (range (n + 1)).sup (centralCyclicThirdLayerFourProfileExponent n)

/-- The finite bound with the two chart families and all generator ranks included. -/
noncomputable def centralCyclicThirdLayerFourFiniteExponent (n : ℕ) : ℕ :=
  centralCyclicThirdLayerFourFiniteMaximum n + Nat.clog 2 (2 * (n + 1) ^ 2)

/-- Count the actual cyclic order-four families using the exact finite chart bound. -/
theorem gWith_centralCyclicThirdLayerFour_le_finite (n : ℕ) :
    gWith HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour (2 ^ n) ≤
      2 ^ centralCyclicThirdLayerFourFiniteExponent n := by
  classical
  let I := {i : Fin (n + 1) × Bool //
    if i.2 then 3 ≤ i.1.val ∧ i.1.val + 5 ≤ n else 2 ≤ i.1.val ∧ i.1.val + 4 ≤ n}
  let C (i : I) (G : FiniteGrp.{0}) :=
    if i.val.2 then HasLargeRankCyclicThirdLayerChart i.val.1.val (n - i.val.1.val - 2) G
    else HasLowRankCyclicThirdLayerChart i.val.1.val (n - i.val.1.val - 2) G
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n)
    (P := HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour) (fun _ hG hp => by
      obtain ⟨d, k, hdk, h | h⟩ := centralCyclicThirdLayerOrderFour_chart_cover hG hp
      · have hd : d + 5 ≤ n := by omega
        refine ⟨⟨(⟨d, by omega⟩, true), h.1, hd⟩, ?_⟩
        change HasLargeRankCyclicThirdLayerChart d (n - d - 2) _
        rw [show n - d - 2 = k by omega]
        exact h.2.2
      · have hd : d + 4 ≤ n := by omega
        refine ⟨⟨(⟨d, by omega⟩, false), h.1, hd⟩, ?_⟩
        change HasLowRankCyclicThirdLayerChart d (n - d - 2) _
        rw [show n - d - 2 = k by omega]
        exact h.2.2)
  have hI : Fintype.card I ≤ (n + 1) * 2 := by
    rw [← Nat.card_eq_fintype_card]
    calc
      _ ≤ Nat.card (Fin (n + 1) × Bool) := Finite.card_subtype_le _
      _ = _ := by rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  let M := centralCyclicThirdLayerFourFiniteMaximum n
  have hb (i : I) : gWith (C i) (2 ^ n) ≤ (n + 1) * 2 ^ M := by
    rcases i with ⟨⟨i, b⟩, hi⟩
    let d := i.val
    let k := n - d - 2
    have hM : centralCyclicThirdLayerFourProfileExponent n d ≤ M :=
      Finset.le_sup (f := centralCyclicThirdLayerFourProfileExponent n) (mem_range.mpr i.isLt)
    cases b
    · change 2 ≤ d ∧ d + 4 ≤ n at hi
      have hk : 2 ≤ k := by dsimp [k]; omega
      have horder : (2 + k) + d = n := by dsimp [k]; omega
      have hc := gWith_lowRankCyclicThirdLayerChart_le hi.1 hk
      rw [horder] at hc
      have hle := (le_max_right _ _).trans hM
      exact hc.trans (Nat.mul_le_mul (Nat.succ_le_succ (by dsimp [k]; omega))
        (Nat.pow_le_pow_right (by decide) hle))
    · change 3 ≤ d ∧ d + 5 ≤ n at hi
      have horder : (2 + k) + d = n := by dsimp [k]; omega
      have hc := gWith_largeRankCyclicThirdLayerChart_le d k
      rw [horder] at hc
      have hle := (le_max_left _ _).trans hM
      exact hc.trans (Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))
        (Nat.pow_le_pow_right (by decide) hle))
  calc
    _ ≤ ∑ i : I, gWith (C i) (2 ^ n) := hsum
    _ ≤ ∑ _i : I, (n + 1) * 2 ^ M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card I * ((n + 1) * 2 ^ M) := by simp
    _ ≤ ((n + 1) * 2) * ((n + 1) * 2 ^ M) := Nat.mul_le_mul_right _ hI
    _ = (2 * (n + 1) ^ 2) * 2 ^ M := by ring
    _ ≤ 2 ^ Nat.clog 2 (2 * (n + 1) ^ 2) * 2 ^ M :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, add_comm]; rfl

/-- The cyclic contribution fits rows 47 through 51 with sixteen bits in reserve. -/
theorem gWith_centralCyclicThirdLayerFour_le_finite_rows {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 16) := by
  refine (gWith_centralCyclicThirdLayerFour_le_finite n).trans (Nat.pow_le_pow_right (by decide) ?_)
  interval_cases n <;> decide +kernel

end Erdos1160.Higman

namespace Erdos1160

open Subgroup Higman

/-- The residual groups have noncentral second layer and a third layer of order at
least four, outside the central order-four case. -/
def FiniteDyadicCentralFourResidual (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  ¬ R ≤ center G ∧ 4 ≤ Nat.card (exponentTwoLayer R) ∧ ¬ HasNoncentralSecondLayerAndCentralThirdLayerOrderFour G

/-- The count left after the central, next-layer-order-two, and central next-layer-order-four contributions. -/
def FiniteDyadicCentralFourResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicCentralFourResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) + 2 ^ (u - 16)) ≤ 2 ^ u

/-- Every central third layer of order four is counted independently of the new residual budget. -/
theorem finiteDyadicElementaryFourResidualBudget_of_centralFour {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicCentralFourResidualBudget n) : FiniteDyadicElementaryFourResidualBudget n := by
  let C (b : Bool) := if b then HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour
    else FiniteDyadicCentralFourResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := FiniteDyadicElementaryFourResidual)
    (fun G _ hG => by
      by_cases hFour : HasNoncentralSecondLayerAndCentralThirdLayerOrderFour G
      · rcases centralThirdLayerOrderFour_cover hFour with h | h
        · exact (hG.2.2 h).elim
        · exact ⟨true, h⟩
      · exact ⟨false, hG.1, hG.2.1, hFour⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith FiniteDyadicElementaryFourResidual (2 ^ n) ≤
    gWith HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour (2 ^ n) +
      gWith FiniteDyadicCentralFourResidual (2 ^ n) at hsum
  have hc := gWith_centralCyclicThirdLayerFour_le_finite_rows hn hn'
  unfold FiniteDyadicCentralFourResidualBudget at hbudget
  unfold FiniteDyadicElementaryFourResidualBudget
  omega

/-- The first five dyadic group bounds follow from the new residual count. -/
theorem twoGroupCount_of_finiteDyadicCentralFourResidualBudget {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicCentralFourResidualBudget n) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n :=
  twoGroupCount_of_finiteDyadicElementaryFourResidualBudget hn hn'
    (finiteDyadicElementaryFourResidualBudget_of_centralFour hn hn' hbudget)

/-- Assemble the finite dyadic table with the first five rows reduced to the
remaining noncentral or larger third layers. -/
theorem twoGroupCountsBelow_256_of_centralFour_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicCentralFourResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith (fun G => Table255Residual G ∧ ¬ Higman.HasCentralElementarySquares G) (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876) : TwoGroupCountsBelow 256 :=
  twoGroupCountsBelow_256_of_elementaryFour_residual_rows
    (fun n hn hn' => finiteDyadicElementaryFourResidualBudget_of_centralFour hn hn' (hfirst n hn hn')) hmiddle hlast

end Erdos1160

/-- info: 'Erdos1160.Higman.gWith_centralCyclicThirdLayerFour_le_finite_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralCyclicThirdLayerFour_le_finite_rows

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_centralFour_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_centralFour_residual_rows
