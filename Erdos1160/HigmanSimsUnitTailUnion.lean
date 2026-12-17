module

public import Erdos1160.HigmanSimsUnitTailJacobi
public import Erdos1160.HigmanSimsLargeLeastCore

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
meta import Lean.Elab.Tactic.Omega

/-!
# Counting all unit-tail profiles in the middle-rank window
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d l a : ℕ}

/-- The tail has at least two layers and the generating rank lies in the
window of the scalar Jacobi estimate. -/
structure SimsUnitTailWindow (P : SimsOuterProfile m d (l + 2)) : Prop extends SimsUnitTailShape P where
  tailLength : 2 ≤ l
  height : 1024 ≤ m - d
  lower : 19 * (m - d) ≤ 10 * d
  upper : 10 * d ≤ 21 * (m - d)

/-- An actual unit-tail witness whose core is small enough for the scalar Jacobi estimate. -/
def HasSimsSmallCoreUnitTailProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d l : ℕ) (P : SimsOuterProfile m d (l + 2)) (_W : P.Witness G),
    SimsUnitTailWindow P ∧ 2 * P.coreSize ≤ m - d + 8

private def HasSmallUnitTailAtRank (m d l a : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : SimsOuterProfile m d (l + 2)) (W : P.Witness G), SimsUnitTailShape P ∧
    2 * P.coreSize ≤ m - d + 8 ∧ a ≤ P.layout.layerSize 2 ∧ W.HasScalarJacobiRank a

/-- Pay for the triple of indices while the margin and profile cap still use the same height. -/
private theorem smallUnitTailTriple_le (hd : d ≤ m) (hz : 1024 ≤ m - d)
    (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d)) (hl : 2 ≤ l) (hlz : l ≤ m - d)
    (ha : 1 ≤ a) :
    (((m + 1) ^ 3 : ℕ) : ℝ) * gWith (HasSmallUnitTailAtRank m d l a) (2 ^ m) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let z := m - d
  let I := {P : SimsOuterProfile m d (l + 2) // SimsUnitTailShape P ∧ 2 * P.coreSize ≤ z + 8 ∧
    a ≤ P.layout.layerSize 2}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : i.val.Witness G, W.HasScalarJacobiRank a
  let B := higmanExponent (m + 1) - m
  let C := (z : ℝ) ^ 2 / 3
  have hcount (i : I) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ (B - C) := by
    have he := i.property.1.orderExponent_eq
    exact i.property.1.gWith_jacobiRank_le (by dsimp [z]; omega) hz hlo hhi hl i.property.2.1 ha i.property.2.2
  have hsum : gWith (HasSmallUnitTailAtRank m d l a) (2 ^ m) ≤ ∑ i, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨P, W, hP, hs, hr, hW⟩
    exact ⟨⟨P, hP, hs, hr⟩, W, hW⟩
  have hsum' : (gWith (HasSmallUnitTailAtRank m d l a) (2 ^ m) : ℝ) ≤ Nat.card I * 2 ^ (B - C) := calc
    _ ≤ ∑ i, (gWith (F i) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2 : ℝ) ^ (B - C) := Finset.sum_le_sum fun i _ => hcount i
    _ = _ := by simp [Nat.card_eq_fintype_card]
  have hI : Nat.card I ≤ Nat.card (SimsOuterProfile m d (l + 2)) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hbits := (Nat.mul_le_mul_left ((m + 1) ^ 3) hI).trans
    (card_simsUnitTailProfiles_mul_choices_le (by dsimp [z]; omega : m = d + z) hz hhi hl hlz)
  have hcast : (↑((m + 1) ^ 3 : ℕ) : ℝ) * Nat.card I ≤ (2 : ℝ) ^ C := by
    have h : (↑((m + 1) ^ 3 : ℕ) : ℝ) * Nat.card I ≤ (2 : ℝ) ^ (z ^ 2 / 3) := by exact_mod_cast hbits
    rw [← Real.rpow_natCast] at h
    apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast Nat.div_mul_le_self (z ^ 2) 3
  calc
    _ ≤ (↑((m + 1) ^ 3 : ℕ) : ℝ) * (Nat.card I * 2 ^ (B - C)) := mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ ≤ 2 ^ C * 2 ^ (B - C) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]

private abbrev UnitTailTriple (m : ℕ) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

/-- Sum all small-core groups over generating rank, tail length, scalar rank and outer profiles. -/
theorem gWith_simsSmallCoreUnitTailProfile_le_higman (m : ℕ) :
    (gWith (HasSimsSmallCoreUnitTailProfile m) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let T := {p : UnitTailTriple m // 1024 ≤ m - p.1.val ∧
    19 * (m - p.1.val) ≤ 10 * p.1.val ∧ 10 * p.1.val ≤ 21 * (m - p.1.val) ∧
    2 ≤ p.2.1.val ∧ p.2.1.val ≤ m - p.1.val ∧ 1 ≤ p.2.2.val}
  let : Fintype T := Fintype.ofFinite _
  let F (p : T) := HasSmallUnitTailAtRank m p.val.1.val p.val.2.1.val p.val.2.2.val
  let B := higmanExponent (m + 1) - m
  let M := (m + 1) ^ 3
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have hp (p : T) : (gWith (F p) (2 ^ m) : ℝ) ≤ 2 ^ B / M := by
    obtain ⟨hz, hlo, hhi, hl, hlz, ha⟩ := p.property
    apply (le_div_iff₀ hM).mpr
    rw [mul_comm]
    exact smallUnitTailTriple_le (Nat.le_of_lt_succ p.val.1.isLt) hz hlo hhi hl hlz ha
  have hsum : gWith (HasSimsSmallCoreUnitTailProfile m) (2 ^ m) ≤ ∑ p, gWith (F p) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG ⟨d, l, P, W, hP, hs⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨a, ha, hW⟩ := hP.toSimsUnitTailShape.exists_actionRank W (by have := hP.tailLength; omega)
    have he := hP.toSimsUnitTailShape.orderExponent_eq
    have har := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
    let p : UnitTailTriple m := (⟨d, by omega⟩, ⟨l, by omega⟩, ⟨a, by omega⟩)
    exact ⟨⟨p, hP.height, hP.lower, hP.upper, hP.tailLength, by dsimp [p]; omega, (Finset.mem_Icc.mp ha).1⟩,
      P, W, hP.toSimsUnitTailShape, hs, har, hW⟩
  have hcard : Nat.card T ≤ M := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (by
    change Nat.card (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) = _
    simp [M, pow_succ, Nat.mul_assoc])
  calc
    _ ≤ ∑ p, (gWith (F p) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : T, ((2 : ℝ) ^ B / M) := Finset.sum_le_sum fun p _ => hp p
    _ = (Nat.card T : ℝ) * (2 ^ B / M) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (M : ℝ) * (2 ^ B / M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

/-- A unit-tail chart in the middle window retains the intrinsic least core size. -/
def HasSimsLeastCoreUnitTailProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d l : ℕ) (P : SimsOuterProfile m d (l + 2)) (_W : P.Witness G) (S : SimsPrescribedFirstSecond G),
    SimsUnitTailWindow P ∧ P.coreSize = S.flag.length

/-- The window splits at the small-core threshold. Every remaining witness
satisfies the general large least-core shape at its original cutoff. -/
theorem small_or_large_of_leastCoreUnitTail {G : FiniteGrp.{0}} (hG : HasSimsLeastCoreUnitTailProfile m G) :
    HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsLargeLeastCoreProfile m G := by
  obtain ⟨d, l, P, W, S, hP, hcore⟩ := hG
  by_cases hs : 2 * P.coreSize ≤ m - d + 8
  · exact Or.inl ⟨d, l, P, W, hP, hs⟩
  have he := hP.toSimsUnitTailShape.orderExponent_eq
  have hlo := hP.lower
  have hz := hP.height
  have hl := hP.tailLength
  exact Or.inr ⟨⟨d, by omega⟩, ⟨⟨l + 2, by omega⟩, show 3 ≤ l + 2 by omega⟩, P, W, S,
    ⟨show 5 * (m - d) ≤ 3 * d by omega, hP.binaryFirst, hP.binarySecond, by omega, by omega⟩, hcore⟩

/-- All unit tails of length at least two in the middle-rank window with
a prescribed least core cost at most two adjacent-exponent Higman allowances. -/
theorem gWith_simsLeastCoreUnitTailProfile_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (gWith (HasSimsLeastCoreUnitTailProfile m) (2 ^ m) : ℝ) ≤
      2 * (2 : ℝ) ^ (higmanExponent (m + 1) - m) := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![HasSimsSmallCoreUnitTailProfile m, HasSimsLargeLeastCoreProfile m]
  have hc : gWith (HasSimsLeastCoreUnitTailProfile m) (2 ^ m) ≤
      gWith (HasSimsSmallCoreUnitTailProfile m) (2 ^ m) + gWith (HasSimsLargeLeastCoreProfile m) (2 ^ m) := by
    have h := gWith_le_sum_of_order_cover F (P := HasSimsLeastCoreUnitTailProfile m) (n := 2 ^ m)
      (fun _ _ hG => (small_or_large_of_leastCoreUnitTail hG).elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩))
    simpa [F, Fin.sum_univ_two] using h
  rw [two_mul]
  exact ((Nat.cast_le (α := ℝ)).mpr hc).trans (by
    rw [Nat.cast_add]
    exact add_le_add (gWith_simsSmallCoreUnitTailProfile_le_higman m) (gWith_simsLargeLeastCoreProfile_le_higman hm))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsLeastCoreUnitTailProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsLeastCoreUnitTailProfile_le_higman
