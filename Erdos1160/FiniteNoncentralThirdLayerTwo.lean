module

public import Erdos1160.HigmanNoncentralThirdLayerEffective
public import Erdos1160.TwoGroupTable
import all Erdos1160.HigmanRankOneThirdLayerEffective
import all Erdos1160.ThirdLayerLargePairingEffective
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts with noncentral Frattini subgroup and next layer of order two

The existing rank-one and higher-rank Jacobi chart counts bound each generating
rank. Their finite sum fits the quarter-bit table for exponents 47 through 51.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The chart count exponent for a pairing of rank at least two. -/
def largePairingFiniteExponent (n d : ℕ) : ℕ :=
  let k := n - d - 1
  (k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2

/-- The chart count exponent for a pairing of rank one. -/
def rankOnePairingFiniteExponent (n d : ℕ) : ℕ :=
  let k := n - d - 1
  k + ((k + 1) * d * (d + 1) / 2 - 2 * (d - 1).choose 2)

/-- The largest individual chart exponent across all generating ranks and both regimes. -/
def thirdLayerTwoFiniteMaximum (n : ℕ) : ℕ :=
  (range (n + 1)).sup fun d => max (largePairingFiniteExponent n d) (rankOnePairingFiniteExponent n d)

/-- The common exponent bound for both pairing regimes, including their rank sums. -/
def noncentralThirdLayerTwoFiniteExponent (n : ℕ) : ℕ :=
  thirdLayerTwoFiniteMaximum n + Nat.clog 2 (2 * (n + 1) ^ 2)

private theorem gWith_rank_slices_le {n E : ℕ} (P : FiniteGrp.{0} → Prop) (Q : ℕ → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G → Group.rank G ≤ n ∧ Q (Group.rank G))
    (hcount : ∀ d ≤ n, Q d → gWith (fun G => Group.rank G = d ∧ P G) (2 ^ n) ≤ (n + 1) * 2 ^ E) :
    gWith P (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) // Q i.val}
  let : Fintype I := Fintype.ofFinite I
  let C (i : I) (G : FiniteGrp.{0}) := Group.rank G = i.1.val ∧ P G
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  have htotal : gWith P (2 ^ n) ≤ ∑ i : I, gWith (C i) (2 ^ n) := by
    apply gWith_le_sum_of_order_cover C
    intro G hG hP
    obtain ⟨hd, hQ⟩ := hcover G hG hP
    exact ⟨⟨⟨Group.rank G, Nat.lt_succ_of_le hd⟩, hQ⟩, rfl, hP⟩
  calc
    _ ≤ ∑ i : I, gWith (C i) (2 ^ n) := htotal
    _ ≤ ∑ _i : I, (n + 1) * 2 ^ E := by
      exact sum_le_sum fun i _ => hcount i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2
    _ = Fintype.card I * ((n + 1) * 2 ^ E) := by simp
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      exact Nat.mul_le_mul_right _ hI

private theorem finite_pairing_exponents_le {n d : ℕ} (hd : d ≤ n) :
    max (largePairingFiniteExponent n d) (rankOnePairingFiniteExponent n d) ≤
      thirdLayerTwoFiniteMaximum n :=
  Finset.le_sup (f := fun d => max (largePairingFiniteExponent n d) (rankOnePairingFiniteExponent n d))
    (mem_range.mpr (Nat.lt_succ_of_le hd))

private theorem gWith_largeThirdLayerPairing_le_finite (n : ℕ) :
    gWith HasLargeThirdLayerPairing (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ thirdLayerTwoFiniteMaximum n := by
  refine gWith_rank_slices_le _ (fun d => 2 ≤ d ∧ d + 1 ≤ n) ?_ ?_
  · intro G hG hP
    have h := rank_bounds_of_largeThirdLayerPairing hG hP
    exact ⟨by omega, h⟩
  · intro d hd h
    let k := n - d - 1
    have harg : (k + 1) + d = n := by dsimp [k]; omega
    have hc := gWith_largeThirdLayerPairing_le d k
    rw [harg] at hc
    refine hc.trans (Nat.mul_le_mul (Nat.succ_le_succ hd) (Nat.pow_le_pow_right (by decide) ?_))
    exact (le_max_left _ _).trans (finite_pairing_exponents_le hd)

private theorem gWith_rankOneThirdLayerPairing_le_finite (n : ℕ) :
    gWith HasRankOneThirdLayerPairing (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ thirdLayerTwoFiniteMaximum n := by
  refine gWith_rank_slices_le _ (fun d => 2 ≤ d ∧ d + 2 ≤ n) ?_ ?_
  · intro G hG hP
    have h := rank_bounds_of_rankOneThirdLayerPairing hG hP
    exact ⟨by omega, h⟩
  · intro d hd h
    let k := n - d - 1
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hpred : d - 1 + 1 = d := by omega
    have hpred' : d - 1 + 2 = d + 1 := by omega
    have harg : (k + 1) + d = n := by dsimp [k]; omega
    have hc := gWith_rankOneThirdLayerPairing_le (d - 1) hk
    rw [hpred, hpred', harg, mul_assoc, ← pow_add] at hc
    refine hc.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) ?_))
    exact (le_max_right _ _).trans (finite_pairing_exponents_le hd)

/-- Actual noncentral groups with next exponent-two layer of order two fit the
finite exponent bound obtained from the two chart counts. -/
theorem gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite (n : ℕ) :
    gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) ≤
      2 ^ noncentralThirdLayerTwoFiniteExponent n := by
  let C (b : Bool) (G : FiniteGrp.{0}) : Prop :=
    if b then HasLargeThirdLayerPairing G else HasRankOneThirdLayerPairing G
  have hsum : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) ≤
      gWith HasLargeThirdLayerPairing (2 ^ n) + gWith HasRankOneThirdLayerPairing (2 ^ n) := by
    have h := gWith_le_sum_of_order_cover C (P := HasNoncentralSecondLayerAndThirdLayerOrderTwo)
      (n := 2 ^ n) (by
        intro G _ hG
        rcases thirdLayerPairing_large_or_rankOne hG.1 hG.2 with hp | hp
        · exact ⟨true, hp⟩
        · exact ⟨false, hp⟩)
    rw [Fintype.sum_bool] at h
    exact h
  let M := thirdLayerTwoFiniteMaximum n
  calc
    _ ≤ gWith HasLargeThirdLayerPairing (2 ^ n) + gWith HasRankOneThirdLayerPairing (2 ^ n) := hsum
    _ ≤ (n + 1) ^ 2 * 2 ^ M + (n + 1) ^ 2 * 2 ^ M :=
      Nat.add_le_add (gWith_largeThirdLayerPairing_le_finite n) (gWith_rankOneThirdLayerPairing_le_finite n)
    _ = (2 * (n + 1) ^ 2) * 2 ^ M := by ring
    _ ≤ 2 ^ Nat.clog 2 (2 * (n + 1) ^ 2) * 2 ^ M :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, add_comm]; rfl

/-- The normalized Jacobi charts leave thirty bits for combining this family
with the other counts in the five rows used by exponents 49 through 52. -/
theorem gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite_rows {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 30) := by
  refine (gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite n).trans (Nat.pow_le_pow_right (by decide) ?_)
  interval_cases n <;> decide +kernel

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite_rows
