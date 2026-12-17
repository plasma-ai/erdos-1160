module

public import Erdos1160.HigmanSimsTerminalMixedWindow
public import Erdos1160.SimsMiddleRankRemainder
import all Erdos1160.HigmanSimsLongDoubleFourth
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-!
# Count the terminal mixed window in the existing middle-rank allowance
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private theorem twice_cubic_choices_le_two_pow {m : ℕ} (hm : 16 ≤ m) : 2 * (m + 1) ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    have hg : (m + 1 + 1) ^ 3 ≤ (m + 1) ^ 3 * 2 := by
      nlinarith only [Nat.mul_le_mul_right (m * m) (by omega : 8 ≤ m),
        Nat.mul_le_mul_right m (by omega : 1 ≤ m), hm]
    calc
      _ ≤ 2 * ((m + 1) ^ 3 * 2) := Nat.mul_le_mul_left 2 hg
      _ = (2 * (m + 1) ^ 3) * 2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

/-- Two families with a linear saving together fit one unused triple in the tail sum. -/
theorem gWith_simsSmallCoreTails_or_family_le_higman_of_double {m : ℕ} (hm : 16 ≤ m) (Q : FiniteGrp.{0} → Prop)
    (hQ : (gWith Q (2 ^ m) : ℝ) ≤ 2 * 2 ^ (higmanExponent (m + 1) - m - m)) :
    (gWith (fun G => (HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G) ∨
      Q G) (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let T := {p : UnitOrDoubleFourthTriple m // 1024 ≤ m - p.1.val ∧
    19 * (m - p.1.val) ≤ 10 * p.1.val ∧ 10 * p.1.val ≤ 21 * (m - p.1.val) ∧
    2 ≤ p.2.1.val ∧ p.2.1.val ≤ m - p.1.val ∧ 1 ≤ p.2.2.val}
  let : Fintype T := Fintype.ofFinite _
  let F (p : T) := HasUnitOrDoubleFourthAtRank m p.val.1.val p.val.2.1.val p.val.2.2.val
  let B := higmanExponent (m + 1) - m
  let M := (m + 1) ^ 3
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have hp (p : T) : (gWith (F p) (2 ^ m) : ℝ) ≤ 2 ^ B / M := by
    obtain ⟨hz, hlo, hhi, hl, hlz, ha⟩ := p.property
    apply (le_div_iff₀ hM).mpr
    rw [mul_comm]
    exact unitOrDoubleFourthTriple_le (Nat.le_of_lt_succ p.val.1.isLt) hz hlo hhi hl hlz ha
  have hsum : gWith (fun G => HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G) (2 ^ m) ≤ ∑ p, gWith (F p) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    intro G hG h
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    rcases h with ⟨d, l, P, W, hP, hs⟩ | ⟨d, l, P, W, S, hz, hlo, hhi, hs⟩
    · obtain ⟨a, ha, hW⟩ := hP.toSimsUnitTailShape.exists_actionRank W (by have := hP.tailLength; omega)
      have he := hP.toSimsUnitTailShape.orderExponent_eq
      have har := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
      let p : UnitOrDoubleFourthTriple m := (⟨d, by omega⟩, ⟨l, by omega⟩, ⟨a, by omega⟩)
      exact ⟨⟨p, hP.height, hP.lower, hP.upper, hP.tailLength, by dsimp [p]; omega, (Finset.mem_Icc.mp ha).1⟩,
        P, W, Or.inl hP.toSimsUnitTailShape, hs, har, hW⟩
    · obtain ⟨a, ha, hW⟩ := S.exists_actionRank W
      have he := S.orderExponent_eq
      have har := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
      have ha₂ := (Finset.mem_Icc.mp ha).1
      let p : UnitOrDoubleFourthTriple m := (⟨d, by omega⟩, ⟨l, by omega⟩, ⟨a, by omega⟩)
      exact ⟨⟨p, hz, hlo, hhi, S.length, by dsimp [p]; omega, by dsimp [p]; omega⟩,
        P, W, Or.inr ⟨S, ha₂⟩, hs, har, hW⟩
  have hcard : Nat.card T + 1 ≤ M := by
    have hn : (0 : UnitOrDoubleFourthTriple m) ∉ Set.range (Subtype.val : T → _) := by
      rintro ⟨p, hp⟩
      have ha := p.property.2.2.2.2.2
      rw [hp] at ha
      exact (by decide : ¬1 ≤ 0) ha
    have hc := Fintype.card_lt_of_injective_of_notMem _ Subtype.val_injective hn
    simpa [Nat.card_eq_fintype_card, UnitOrDoubleFourthTriple, M, pow_succ, Nat.mul_assoc] using hc
  have hterminal : (gWith Q (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ B / M := by
    apply (le_div_iff₀ hM).mpr
    have hcast : 2 * (M : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast twice_cubic_choices_le_two_pow hm
    calc
      _ ≤ (2 * (2 : ℝ) ^ (B - m)) * (M : ℝ) := mul_le_mul_of_nonneg_right hQ hM.le
      _ = (2 : ℝ) ^ (B - m) * (2 * (M : ℝ)) := by ring
      _ ≤ 2 ^ (B - m) * (2 : ℝ) ^ (m : ℝ) := mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), sub_add_cancel]
  let A (G : FiniteGrp.{0}) := HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G
  let K : Fin 2 → FiniteGrp.{0} → Prop := ![A, Q]
  have hc := gWith_le_sum_of_order_cover K (P := fun G => A G ∨ Q G) (n := 2 ^ m) (by
    rintro G _ (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩)
  simp only [Fin.sum_univ_two] at hc
  have hT : (gWith A (2 ^ m) : ℝ) ≤ (Nat.card T : ℝ) * (2 ^ B / M) := calc
    _ ≤ ∑ p, (gWith (F p) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : T, ((2 : ℝ) ^ B / M) := Finset.sum_le_sum fun p _ => hp p
    _ = _ := by simp [Nat.card_eq_fintype_card]
  calc
    _ ≤ (gWith A (2 ^ m) : ℝ) + gWith Q (2 ^ m) := by exact_mod_cast hc
    _ ≤ (Nat.card T : ℝ) * (2 ^ B / M) + (2 ^ B / M) := add_le_add hT hterminal
    _ = ((Nat.card T : ℝ) + 1) * (2 ^ B / M) := by ring
    _ ≤ (M : ℝ) * (2 ^ B / M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

/-- A family with a further linear saving fits one unused triple in the unit-tail and doubled-fourth sum. -/
theorem gWith_simsSmallCoreTails_or_family_le_higman {m : ℕ} (hm : 16 ≤ m) (Q : FiniteGrp.{0} → Prop)
    (hQ : (gWith Q (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m - m)) :
    (gWith (fun G => (HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G) ∨
      Q G) (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m) :=
  gWith_simsSmallCoreTails_or_family_le_higman_of_double hm Q
    (hQ.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

/-- The terminal family fits one unused triple in the unit-tail and doubled-fourth sum. -/
theorem gWith_simsSmallCoreTails_or_terminalMixed_le_higman {m : ℕ} (hm : 16 ≤ m) :
    (gWith (fun G => (HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G) ∨
      HasSimsTerminalMixedWindow m G) (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m) :=
  gWith_simsSmallCoreTails_or_family_le_higman hm _ (gWith_simsTerminalMixedWindow_le_higman m)

end Erdos1160.Higman

namespace Erdos1160

/-- The middle-rank count outside the large core, the two tail shapes, and the terminal mixed window. -/
def NonabelianMiddleRankAfterTerminalMixedBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n + 1 →
    (gWith (fun G => NonabelianMiddleRankFamily n G ∧
      ¬ Higman.HasSimsLargeLeastCoreProfile n G ∧
      ¬ ((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
        Higman.HasSimsTerminalMixedWindow n G)) (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)

/-- Two families with one Higman allowance each restore the full middle-rank count. -/
theorem nonabelianMiddleRankPowerBound_of_two_counted_families {M C : ℕ}
    (P Q : ℕ → FiniteGrp.{0} → Prop)
    (hP : ∀ n, 256 ≤ n → (gWith (P n) (2 ^ n) : ℝ) ≤ 2 ^ (higmanExponent (n + 1) - n))
    (hQ : ∀ n, 256 ≤ n → (gWith (Q n) (2 ^ n) : ℝ) ≤ 2 ^ (higmanExponent (n + 1) - n))
    (h : ∀ n, M ≤ n + 1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
      ¬ P n G ∧ ¬ Q n G) (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)) :
    NonabelianMiddleRankPowerBound (max 257 M) (C + 2) := by
  intro n hn
  let A := P n
  let B := Q n
  let R := fun G => NonabelianMiddleRankFamily n G ∧ ¬ A G ∧ ¬ B G
  let K : Fin 3 → FiniteGrp.{0} → Prop := ![A, B, R]
  have hc : gWith (NonabelianMiddleRankFamily n) (2 ^ n) ≤
      gWith A (2 ^ n) + gWith B (2 ^ n) + gWith R (2 ^ n) := by
    have hs := Higman.gWith_le_sum_of_order_cover K (P := NonabelianMiddleRankFamily n) (n := 2 ^ n) (by
      intro G _ hg
      by_cases ha : A G
      · exact ⟨0, ha⟩
      by_cases hb : B G
      · exact ⟨1, hb⟩
      · exact ⟨2, hg, ha, hb⟩)
    simpa [K, Fin.sum_univ_three, add_assoc] using hs
  have hcut : 257 ≤ n + 1 := (le_max_left 257 M).trans hn
  have ha := hP n (by omega : 256 ≤ n)
  have hb := hQ n (by omega : 256 ≤ n)
  have hr := h n ((le_max_right 257 M).trans hn)
  calc
    _ ≤ (gWith A (2 ^ n) : ℝ) + gWith B (2 ^ n) + gWith R (2 ^ n) := by exact_mod_cast hc
    _ ≤ _ := (add_le_add (add_le_add ha hb) hr).trans_eq (by push_cast; ring)

/-- Restore the large-core family and any family sharing the other Higman allowance. -/
theorem nonabelianMiddleRankPowerBound_of_counted_family {M C : ℕ} (Q : ℕ → FiniteGrp.{0} → Prop)
    (hQ : ∀ n, 16 ≤ n → (gWith (Q n) (2 ^ n) : ℝ) ≤ 2 ^ (higmanExponent (n + 1) - n))
    (h : ∀ n, M ≤ n + 1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
      ¬ Higman.HasSimsLargeLeastCoreProfile n G ∧ ¬ Q n G) (2 ^ n) : ℝ) ≤
      C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)) :
    NonabelianMiddleRankPowerBound (max 257 M) (C + 2) :=
  nonabelianMiddleRankPowerBound_of_two_counted_families Higman.HasSimsLargeLeastCoreProfile Q
    (fun n hn => Higman.gWith_simsLargeLeastCoreProfile_le_higman (by omega : 100 ≤ n))
    (fun n hn => hQ n (by omega)) h

/-- The expanded profile cover preserves the two-unit allowance and the original cutoff. -/
theorem nonabelianMiddleRankPowerBound_of_terminalMixed_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterTerminalMixedBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C + 2) :=
  nonabelianMiddleRankPowerBound_of_counted_family _ (fun _ hn =>
    Higman.gWith_simsSmallCoreTails_or_terminalMixed_le_higman hn) h

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_terminalMixed_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_terminalMixed_remainder
