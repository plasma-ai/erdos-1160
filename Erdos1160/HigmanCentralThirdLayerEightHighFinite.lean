module

public import Erdos1160.HigmanCentralThirdLayerEightJointChart

public import Erdos1160.HigmanOrderEightFiniteArithmetic

import Erdos1160.BinaryArraySupport
import Erdos1160.HigmanHighScalarOrderEightArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Counts for the high scalar rank of an elementary third layer of order eight
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private def HasFiveRankThreeScalarChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 5 ≤ r ∧ r ≤ d ∧ ∃ hk : r ≤ k, HasDiagonalThreeScalarChart d hk G

private theorem gWith_fiveRankThreeScalarChart_le (d k : ℕ) :
    gWith (HasFiveRankThreeScalarChart d k) (2 ^ ((3 + k) + d)) ≤
      (d + 1) * 2 ^ ((k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k -
        (d.choose 3 - (d - 5).choose 3)) := by
  let I := {r : Fin (d + 1) // 5 ≤ r.val ∧ r.val ≤ k}
  let n := 2 ^ ((3 + k) + d)
  let Q (i : I) := HasDiagonalThreeScalarChart d i.property.2
  let B := 2 ^ ((k + 3) * (d * (d + 1) / 2) + 2 * d * k + 3 * k -
    (d.choose 3 - (d - 5).choose 3))
  have hI : Fintype.card I ≤ d + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  have hb (i : I) : gWith (Q i) n ≤ B := by
    apply (gWith_diagonalThreeScalarChart_le (Nat.le_of_lt_succ i.val.isLt) i.property.2).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.sub_le_sub_left
    apply Nat.sub_le_sub_left
    exact Nat.choose_le_choose 3 (Nat.sub_le_sub_left i.property.1 d)
  calc
    _ ≤ ∑ i : I, gWith (Q i) n := by
      apply gWith_le_sum_of_order_cover Q
      rintro G _ ⟨r, hr, hd, hk, hchart⟩
      exact ⟨⟨⟨r, Nat.lt_succ_of_le hd⟩, hr, hk⟩, hchart⟩
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

private def HasExteriorAction {d k : ℕ} (r : ℕ) (A B : Fin d → Fin k → ZMod 2) : Prop :=
  (∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ A i j = 1) ∨
    (∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ B i j = 1)

private def HasSupportedActions {d k : ℕ} (r : ℕ) (A B : Fin d → Fin k → ZMod 2) : Prop :=
  HasBinaryArraySupport d r A ∧ HasBinaryArraySupport d r B

private theorem card_pairOfArrays_le {d k : ℕ}
    (P : (Fin d → Fin k → ZMod 2) → (Fin d → Fin k → ZMod 2) → Prop) :
    Nat.card {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) // P A.1 A.2} ≤
      2 ^ (2 * d * k) := by
  calc
    _ ≤ Nat.card ((Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, ← pow_add]
      congr 1
      rw [Nat.mul_comm k d, Nat.mul_assoc, Nat.two_mul]

private theorem card_pairOfSupportedActions_le {d k r : ℕ} (hk : r ≤ k) :
    Nat.card {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) // HasSupportedActions r A.1 A.2} ≤
      2 ^ (2 * r * d) := by
  let X := {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport d r A}
  let e (A : {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) // HasSupportedActions r A.1 A.2}) :
      X × X := (⟨A.val.1, A.property.1⟩, ⟨A.val.2, A.property.2⟩)
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
  have h := card_binaryArrays_with_support_le (le_refl d) hk
  calc
    _ ≤ Nat.card (X × X) := Nat.card_le_card_of_injective e he
    _ = Nat.card X * Nat.card X := Nat.card_prod X X
    _ ≤ (2 ^ (d * r)) * (2 ^ (d * r)) := Nat.mul_le_mul h h
    _ = _ := by rw [← pow_add, Nat.mul_assoc, Nat.mul_comm r d, Nat.two_mul]

private theorem gWith_exteriorActions_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasJointThreeScalarChart d hk (HasExteriorAction r)) (2 ^ ((3 + k) + d)) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - (d - 1).choose 2 +
        3 * (d * (d + 1) / 2) + 3 * k + 2 * d * k) := by
  apply gWith_jointThreeScalarChart_le hd hk _ (card_pairOfArrays_le _)
  intro A B h
  rcases h with ⟨i, j, hj, hij⟩ | ⟨i, j, hj, hij⟩
  · exact Or.inl (choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior
      hk (scalarArrayPairing A) i j hj (by simpa only [scalarArrayPairing_apply_single] using hij))
  · exact Or.inr (choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior
      hk (scalarArrayPairing B) i j hj (by simpa only [scalarArrayPairing_apply_single] using hij))

private theorem gWith_supportedActions_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasJointThreeScalarChart d hk (HasSupportedActions r)) (2 ^ ((3 + k) + d)) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) +
        3 * (d * (d + 1) / 2) + 3 * k + 2 * r * d) := by
  simpa only [Nat.sub_zero] using
    gWith_jointThreeScalarChart_le (s := 0) hd hk _ (card_pairOfSupportedActions_le hk)
      (fun _ _ _ => Or.inl (Nat.zero_le _))

private theorem highScalarEightThirdLayer_jointCover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerEightHighScalar G) :
    ∃ (d k : ℕ) (_ : 4 ≤ d) (hk : 4 ≤ k), d + k + 3 = n ∧
      ((5 ≤ d ∧ 5 ≤ k ∧ HasFiveRankThreeScalarChart d k G) ∨
        HasJointThreeScalarChart d hk (HasExteriorAction 4) G ∨
        HasJointThreeScalarChart d hk (HasSupportedActions 4) G) := by
  classical
  obtain ⟨hcent, e, c, hc, hr⟩ := h
  obtain ⟨d, k, hdk, _, hd, hk⟩ := exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
  obtain ⟨r, hrd, hrk, hrank, C, hC, _, hChart⟩ := exists_diagonalJointEightChart hd hk hcent e c hc
  have hr' : 4 ≤ r := by rwa [hrank]
  refine ⟨d, k, hr'.trans hrd, hr'.trans hrk, hdk, ?_⟩
  by_cases h5 : 5 ≤ r
  · exact Or.inl ⟨h5.trans hrd, h5.trans hrk, r, h5, hrd, hrk, C, hC.1, hChart⟩
  right
  obtain rfl : r = 4 := by omega
  let A (i : Fin d) (j : Fin k) := C.action i j 1
  let B (i : Fin d) (j : Fin k) := C.action i j 2
  by_cases he : HasExteriorAction 4 A B
  · exact Or.inl ⟨C, ⟨hC.1, he, hC.2.2⟩, hChart⟩
  right
  have hu : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide +kernel
  have hA : HasBinaryArraySupport d 4 A := by
    intro i j hij
    have hj := hij.resolve_left (Nat.not_le.mpr i.isLt)
    exact (hu (A i j)).resolve_right (fun h1 => he (Or.inl ⟨i, j, hj, h1⟩))
  have hB : HasBinaryArraySupport d 4 B := by
    intro i j hij
    have hj := hij.resolve_left (Nat.not_le.mpr i.isLt)
    exact (hu (B i j)).resolve_right (fun h1 => he (Or.inr ⟨i, j, hj, h1⟩))
  exact ⟨C, ⟨hC.1, ⟨hA, hB⟩, hC.2.2⟩, hChart⟩


private def HasHighEightFiniteChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ hk : 4 ≤ k, (5 ≤ d ∧ 5 ≤ k ∧ HasFiveRankThreeScalarChart d k G) ∨
    HasJointThreeScalarChart d hk (HasExteriorAction 4) G ∨
    HasJointThreeScalarChart d hk (HasSupportedActions 4) G

private theorem gWith_highEightFiniteChart_le {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 51)
    (hdk : d + k + 3 = n) (hd : 4 ≤ d) (hk : 4 ≤ k) :
    gWith (HasHighEightFiniteChart d k) (2 ^ ((3 + k) + d)) ≤
      2 ^ (twoGroupBound n / 4 - 36 + 2) := by
  let N := 2 ^ ((3 + k) + d)
  let E := twoGroupBound n / 4 - 36
  let Q : Fin 3 → FiniteGrp.{0} → Prop := ![
    fun G => 5 ≤ d ∧ 5 ≤ k ∧ HasFiveRankThreeScalarChart d k G,
    HasJointThreeScalarChart d hk (HasExteriorAction 4),
    HasJointThreeScalarChart d hk (HasSupportedActions 4)]
  have hsum := gWith_le_sum_of_order_cover Q (n := N) (P := HasHighEightFiniteChart d k)
    (fun _ _ ⟨_, h⟩ => by
      rcases h with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩)
  have hke : n - d - 3 = k := by omega
  have hExp := highScalarOrderEightExponents_le hlo hhi hd (hke.symm ▸ hk)
  dsimp only at hExp
  rw [hke] at hExp
  have hfive :
      gWith (fun G => 5 ≤ d ∧ 5 ≤ k ∧ HasFiveRankThreeScalarChart d k G) N ≤ 2 ^ E := by
    by_cases hh : 5 ≤ d ∧ 5 ≤ k
    · have hcov := gWith_le_of_order_cover (n := N)
          (P := fun G => 5 ≤ d ∧ 5 ≤ k ∧ HasFiveRankThreeScalarChart d k G)
          (Q := HasFiveRankThreeScalarChart d k) (fun _ _ h => h.2.2)
      let D := d * (d + 1) / 2
      let S := d.choose 3 - (d - 5).choose 3
      have hle : S ≤ k * D := by
        have h := finrank_ker_diagonalJacobi_add_choose hh.1 hh.2
        dsimp only [S, D]
        omega
      have heq : (k + 3) * D + 2 * d * k + 3 * k - S =
          k * D - S + 3 * D + 3 * k + 2 * d * k := by
        rw [Nat.add_mul]
        omega
      calc
        _ ≤ (d + 1) * 2 ^ ((k + 3) * D + 2 * d * k + 3 * k - S) :=
          hcov.trans (gWith_fiveRankThreeScalarChart_le d k)
        _ ≤ 2 ^ Nat.clog 2 (d + 1) * 2 ^ ((k + 3) * D + 2 * d * k + 3 * k - S) :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
        _ ≤ _ := by
          rw [← pow_add, Nat.add_comm (Nat.clog 2 (d + 1)), heq]
          exact Nat.pow_le_pow_right (by decide) (hExp.2.2 hh.1 hh.2)
    · have hempty : classesWith (fun G => 5 ≤ d ∧ 5 ≤ k ∧ HasFiveRankThreeScalarChart d k G) N = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨_, hG⟩, _⟩
        exact hh ⟨hG.1, hG.2.1⟩
      simp only [gWith, hempty, Set.ncard_empty, Nat.zero_le]
  have hcases (i : Fin 3) : gWith (Q i) N ≤ 2 ^ E := by
    fin_cases i
    · exact hfive
    · exact (gWith_exteriorActions_le hd hk).trans (Nat.pow_le_pow_right (by decide) hExp.1)
    · exact (gWith_supportedActions_le hd hk).trans
        (Nat.pow_le_pow_right (by decide) (by simpa only [show 2 * 4 = 8 by decide] using hExp.2.1))
  calc
    _ ≤ ∑ i, gWith (Q i) N := hsum
    _ ≤ ∑ _i : Fin 3, 2 ^ E := Finset.sum_le_sum fun i _ => hcases i
    _ = 3 * (2 : ℕ) ^ E := by simp
    _ ≤ 2 ^ 2 * (2 : ℕ) ^ E := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [← pow_add, Nat.add_comm 2]

/-- The high-scalar group count over exponents 47 through 51 fits the finite
table allowance with a reserve of 28 bits. -/
theorem gWith_centralThirdLayerEightHighScalar_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 51) :
    gWith HasCentralThirdLayerEightHighScalar (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 28) := by
  have h := gWith_orderEightChartCover_le_finite n 4 (twoGroupBound n / 4 - 36 + 2) hhi
    HasCentralThirdLayerEightHighScalar HasHighEightFiniteChart
    (fun _ hG hG' => by
      obtain ⟨d, k, hd, hk, hdk, hc⟩ := highScalarEightThirdLayer_jointCover hG hG'
      exact ⟨d, k, hdk, hd, hk, hk, hc⟩)
    (fun _ _ hdk hd hk => gWith_highEightFiniteChart_le hlo hhi hdk hd hk)
  have hbudget : 36 ≤ twoGroupBound n / 4 := by
    have ht : ∀ a : Fin 5, 36 ≤ twoGroupBound (47 + a.val) / 4 := by decide +kernel
    have ha := ht ⟨n - 47, by omega⟩
    simpa only [show 47 + (n - 47) = n by omega] using ha
  exact h.trans_eq (congrArg (2 ^ ·) (by omega))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerEightHighScalar_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerEightHighScalar_le_finite
