module

public import Erdos1160.BinaryArraySupport
public import Erdos1160.FiniteCentralThirdLayerFourScalar
public import Erdos1160.HigmanCentralThirdLayerFourJointChart
import all Erdos1160.FiniteNoncentralThirdLayerTwo
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts for a third layer of order four with scalar rank three

An exterior column of the second scalar action gives independent Jacobi
constraints. A second action with no such column has fewer coefficients.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The first scalar can have rank three, and neither scalar can reach rank four
in any choice of central coordinates. -/
def HasCentralThirdLayerFourMaxScalarRankThree (G : FiniteGrp.{0}) : Prop :=
  HasCentralThirdLayerFourLargeScalar G ∧ ¬ HasCentralThirdLayerFourScalarRankAtLeast 4 G

/-- The maximal exponent for each of the two rank-three chart counts. -/
def centralThirdLayerFourRankThreeChartExponent (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - 3).choose 3
  max (k * D - S + 2 * D + 2 * k + d * 3)
    (k * D - S - (d - 1).choose 2 + 2 * D + 2 * k + d * k)

/-- The actual rank-three groups are covered by the supported and exterior charts. -/
theorem gWith_centralThirdLayerFourMaxScalarRankThree_le {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourMaxScalarRankThree G) (2 ^ ((2 + k) + d)) ≤
      2 ^ (centralThirdLayerFourRankThreeChartExponent d k + 1) := by
  classical
  let S := HasBinaryArraySupport (d := d) (k := k) d 3
  let O (A : Fin d → Fin k → ZMod 2) := ∃ (i : Fin d) (j : Fin k), 3 ≤ j.val ∧ A i j = 1
  let C (b : Bool) := HasJointTwoScalarChart d hk (if b then O else S)
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ ((2 + k) + d) →
      Group.rank G = d ∧ HasCentralThirdLayerFourMaxScalarRankThree G → ∃ b, C b G := by
    intro G hG h
    have hK := thirdLayer_card_of_two_coordinates h.2.1.2.choose
    obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG h.1 hK
    obtain ⟨r, hr, hrk, hR, J, hJ, hChart⟩ := exists_rankAtLeast_jointTwoScalarChart (s := 3) hv hw h.2.1
    have hr' : r.val = 3 := by
      by_contra hne
      have h4 : 4 ≤ r.val := by omega
      obtain ⟨hc, e, c, hcomm, hp⟩ := hR
      exact h.2.2 ⟨hc, e, c, hcomm, h4.trans hp⟩
    have hrFin : r = ⟨3, Nat.lt_succ_of_le hd⟩ := Fin.ext hr'
    subst r
    let A : Fin d → Fin k → ZMod 2 := fun i j => J.action i j 1
    have hDiag : DiagonalTwoScalarRelators (r := 3) hk J := hJ.1
    by_cases hS : S A
    · exact ⟨false, J, ⟨hDiag, hS, hJ.2.2⟩, hChart⟩
    · have hO : O A := by
        change ¬ HasBinaryArraySupport d 3 A at hS
        unfold HasBinaryArraySupport at hS
        push Not at hS
        obtain ⟨i, j, hcut, hnonzero⟩ := hS
        have hcut' : 3 ≤ j.val := hcut.resolve_left (Nat.not_le.mpr i.isLt)
        have hz (x : ZMod 2) : x ≠ 0 → x = 1 := by
          revert x
          decide +kernel
        exact ⟨i, j, hcut', hz _ hnonzero⟩
      exact ⟨true, J, ⟨hDiag, hO, hJ.2.2⟩, hChart⟩
  have hsum := gWith_le_sum_of_order_cover C hcover
  rw [Fintype.sum_bool] at hsum
  have hS := gWith_jointTwoScalarChart_le (s := 0) hd hk S
    (card_binaryArrays_with_support_le (Nat.le_refl d) hk) (fun _ _ => Nat.zero_le _)
  have hOCard : Nat.card {A // O A} ≤ 2 ^ (d * k) := by
    apply (Nat.card_le_card_of_injective (Subtype.val : {A // O A} → (Fin d → Fin k → ZMod 2))
      Subtype.val_injective).trans_eq
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul, Nat.mul_comm]
  have hO := gWith_jointTwoScalarChart_exterior_le hd hk O hOCard (fun _ h => h)
  let M := centralThirdLayerFourRankThreeChartExponent d k
  have hS' : gWith (C false) (2 ^ ((2 + k) + d)) ≤ 2 ^ M := by
    apply hS.trans
    exact Nat.pow_le_pow_right (by decide) (by
      simpa only [Nat.sub_zero, M, centralThirdLayerFourRankThreeChartExponent] using le_max_left _ _)
  have hO' : gWith (C true) (2 ^ ((2 + k) + d)) ≤ 2 ^ M := by
    exact hO.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact hsum.trans ((Nat.add_le_add hO' hS').trans_eq (by rw [pow_succ, Nat.mul_two]))

/-- The admissible rank-three contribution at a fixed generator rank. -/
def centralThirdLayerFourRankThreeProfileExponent (n d : ℕ) : ℕ :=
  if 3 ≤ d ∧ d + 5 ≤ n then centralThirdLayerFourRankThreeChartExponent d (n - d - 2) + 1 else 0

/-- The common exponent for the finite rank-three sum. -/
noncomputable def centralThirdLayerFourRankThreeFiniteExponent (n : ℕ) : ℕ :=
  (range (n + 1)).sup (centralThirdLayerFourRankThreeProfileExponent n) + Nat.clog 2 ((n + 1) ^ 2)

/-- The rank-three profile count summed over all generator ranks. -/
theorem gWith_centralThirdLayerFourMaxScalarRankThree_le_finite (n : ℕ) :
    gWith HasCentralThirdLayerFourMaxScalarRankThree (2 ^ n) ≤ 2 ^ centralThirdLayerFourRankThreeFiniteExponent n := by
  let M := (range (n + 1)).sup (centralThirdLayerFourRankThreeProfileExponent n)
  have hsum : gWith HasCentralThirdLayerFourMaxScalarRankThree (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ M := by
    refine gWith_rank_slices_le _ (fun d => 3 ≤ d ∧ d + 5 ≤ n) ?_ ?_
    · intro G hG hP
      have h := rank_bounds_of_centralThirdLayerFourLargeScalar hG hP.1
      exact ⟨by omega, h⟩
    · intro d hd h
      let k := n - d - 2
      have hk : 3 ≤ k := by dsimp [k]; omega
      have harg : (2 + k) + d = n := by dsimp [k]; omega
      have hc := gWith_centralThirdLayerFourMaxScalarRankThree_le h.1 hk
      rw [harg] at hc
      have hE : centralThirdLayerFourRankThreeChartExponent d k + 1 ≤ M := by
        simpa only [centralThirdLayerFourRankThreeProfileExponent, ite_eq_left h, k, M] using
          (Finset.le_sup (f := centralThirdLayerFourRankThreeProfileExponent n)
            (mem_range.mpr (Nat.lt_succ_of_le hd)))
      exact hc.trans ((Nat.pow_le_pow_right (by decide) hE).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  calc
    _ ≤ (n + 1) ^ 2 * 2 ^ M := hsum
    _ ≤ 2 ^ Nat.clog 2 ((n + 1) ^ 2) * 2 ^ M :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, add_comm]; rfl

/-- The combined finite exponent for scalar rank at least three. -/
noncomputable def centralThirdLayerFourLargeScalarFiniteExponent (n : ℕ) : ℕ :=
  max (centralThirdLayerFourRankThreeFiniteExponent n) (centralThirdLayerFourRankFourFiniteExponent n) + 1

/-- Split at scalar rank four and sum the two actual chart counts. -/
theorem gWith_centralThirdLayerFourLargeScalar_le_finite (n : ℕ) :
    gWith HasCentralThirdLayerFourLargeScalar (2 ^ n) ≤ 2 ^ centralThirdLayerFourLargeScalarFiniteExponent n := by
  let C (b : Bool) := if b then HasCentralThirdLayerFourScalarRankAtLeast 4 else
    HasCentralThirdLayerFourMaxScalarRankThree
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n →
      HasCentralThirdLayerFourLargeScalar G → ∃ b, C b G := by
    intro G _ hG
    by_cases h4 : HasCentralThirdLayerFourScalarRankAtLeast 4 G
    · exact ⟨true, h4⟩
    · exact ⟨false, hG, h4⟩
  have hsum := gWith_le_sum_of_order_cover C hcover
  rw [Fintype.sum_bool] at hsum
  let M := max (centralThirdLayerFourRankThreeFiniteExponent n) (centralThirdLayerFourRankFourFiniteExponent n)
  have hthree : gWith (C false) (2 ^ n) ≤ 2 ^ M :=
    (gWith_centralThirdLayerFourMaxScalarRankThree_le_finite n).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hfour : gWith (C true) (2 ^ n) ≤ 2 ^ M :=
    (gWith_centralThirdLayerFourScalarRankFour_le_finite n).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact hsum.trans ((Nat.add_le_add hfour hthree).trans_eq (by
    change 2 ^ M + 2 ^ M = 2 ^ (M + 1)
    rw [pow_succ, Nat.mul_two]))

/-- The entire scalar-rank-at-least-three contribution fits the five finite rows. -/
theorem gWith_centralThirdLayerFourLargeScalar_le_finite_rows {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasCentralThirdLayerFourLargeScalar (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 200) := by
  refine (gWith_centralThirdLayerFourLargeScalar_le_finite n).trans (Nat.pow_le_pow_right (by decide) ?_)
  interval_cases n <;> decide +kernel

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerFourLargeScalar_le_finite_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerFourLargeScalar_le_finite_rows
