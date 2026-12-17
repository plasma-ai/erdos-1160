module

public import Erdos1160.HigmanSimsCommonFirstJointKey
public import Erdos1160.HigmanSimsMixedSquareCover
public import Erdos1160.SimsTerminalMiddleRankRemainder
import all Erdos1160.HigmanSimsTerminalMixedWindow
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Count terminal third layers from height two in the middle-rank window
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- Sum the higher-rank projections and the joint common-first key. -/
theorem gWith_simsJointMixedOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    let power := simsPowerArrayExponent P.layout P.radixExponent c
    gWith (fun G => Nonempty (P.Witness G)) (2 ^ m) ≤
      (t + t.choose 2) * (∑ a ∈ Finset.Icc 2 (min d r),
        2 ^ (power + ((t - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a))) +
      2 ^ (power + (simsCommonFirstJointKeyExponent d r t + (P.sites.higherLeadingCost P.radixExponent +
        ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)))) := by
  let K : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => ∃ W : P.Witness G, W.HasHighMixedProjection, fun G => ∃ W : P.Witness G, W.HasCommonFirstFactor]
  have hcover := gWith_le_sum_of_order_cover K (P := fun G => Nonempty (P.Witness G)) (n := 2 ^ m) (by
    rintro G hG ⟨W⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    have h₃ := W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl
    have he : P.height 3 = P.layout.layerSize 3 := by
      change (∑ j, P.radixExponent (2 + 1) j) = _
      simp [h₃]
    rcases W.high_or_low_mixedProjection h₁ h₂ (he ▸ ht) with h | ⟨D, J, hJ⟩
    · exact ⟨0, W, h⟩
    · obtain ⟨⟨α, B, hα, hB, hf⟩, _⟩ := SimsOuterProfile.Witness.commonFirst_of_low_binary J hJ ht h₃
      exact ⟨1, W, D, J, α, B, hα, hB, hf⟩)
  rw [Fin.sum_univ_two] at hcover
  have hlo := gWith_simsCommonFirstJointOuterProfile_le V h₂
  rw [P.2.1.property] at hlo
  exact hcover.trans (Nat.add_le_add (gWith_simsHighMixedProjectionOuterProfile_le V h₂) hlo)

namespace SimsTerminalProjectionWindow

variable {P : SimsOuterProfile m d 3} {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
variable (S : SimsTerminalProjectionWindow P) (W : P.Witness G)

include S W in
/-- The complete common-first charge at height two, including the power array and excess rows. -/
theorem jointTwo_eq (ht : P.layout.layerSize 3 = 2) :
    let r := P.layout.layerSize 2
    simsPowerArrayExponent P.layout P.radixExponent 3 +
      (simsCommonFirstJointKeyExponent d r (P.layout.layerSize 3) + (P.sites.higherLeadingCost P.radixExponent +
        ∑ j ∈ Finset.range (3 - 2), P.sites.positiveExcessCost W.chart.actual (j + 1))) =
      r * (d.choose 2 - r) + d * (m - d) + 3 * d + 4 * r := by
  intro r
  have ho := S.orderExponent_eq W
  have hz := S.heightBound
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hz' : r + 2 = m - d := by dsimp [r]; omega
  rw [S.power W, higherLeading, Nat.zero_add, S.excess W, ht]
  change d * (r + 2) + r * 2 + (simsCommonFirstJointKeyExponent d r 2 + 2 * (d.choose 2 - r)) = _
  unfold simsCommonFirstJointKeyExponent
  rw [← hz', Nat.sub_mul]
  have h := Nat.mul_le_mul_right (d.choose 2 - r) hr
  omega

include S W in
theorem jointTwo_margin (ht : P.layout.layerSize 3 = 2) :
    let r := P.layout.layerSize 2
    let E := simsPowerArrayExponent P.layout P.radixExponent 3 +
      (simsCommonFirstJointKeyExponent d r (P.layout.layerSize 3) + (P.sites.higherLeadingCost P.radixExponent +
        ∑ j ∈ Finset.range (3 - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)))
    (E : ℝ) + ((m - d : ℕ) : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m - m := by
  intro r E
  let z := m - d
  have ho := S.orderExponent_eq W
  have hm : m = d + z := by dsimp [z]; omega
  have hzr : z = r + 2 := by dsimp [r, z]; omega
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19 * z ≤ 10 * d := S.lower
  have hhi : 10 * d ≤ 21 * z := S.upper
  obtain ⟨_, hrD, _⟩ := choose_bounds hz hlo hhi (show r ≤ z by omega)
  have he : E = r * (d.choose 2 - r) + d * z + 3 * d + 4 * r := S.jointTwo_eq W ht
  have hR := (Nat.cast_inj (R := ℝ)).mpr he
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrD, Nat.cast_choose_two] at hR
  have hzr' : (z : ℝ) = r + 2 := by exact_mod_cast hzr
  have hrz : (r : ℝ) = z - 2 := by linarith only [hzr']
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hh := numeric_margin hz hlo hhi hzr (E := E) (by
    rw [hrz] at hR ⊢
    nlinarith only [hR, sq_nonneg ((z : ℝ) - 2), sq_nonneg (z : ℝ), hd, hz'])
  change (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ _
  conv_rhs => rw [hm]
  simpa only [Nat.cast_add] using hh

include S in
/-- Count the height-two and larger terminal profiles with the same per-profile allowance. -/
theorem gWith_le :
    (gWith (fun H => Nonempty (P.Witness H)) (2 ^ m) : ℝ) ≤
      ((m : ℝ) + 1) ^ 3 * 2 ^ (higmanExponent (m + 1) - m - m - ((m - d : ℕ) : ℝ) ^ 2 / 3) := by
  by_cases ht : 3 ≤ P.layout.layerSize 3
  · exact (S.toMixedWindow ht).gWith_le
  have htwo : P.layout.layerSize 3 = 2 := by have := S.thirdLower; omega
  classical
  let T := {H : FiniteGrp.{0} | Nat.card H = 2 ^ m ∧ Nonempty (P.Witness H)}
  by_cases hn : T.Nonempty
  case neg =>
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    unfold gWith
    change ((Quotient.mk _ '' T).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨G, hG, ⟨V⟩⟩ := hn
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let power := simsPowerArrayExponent P.layout P.radixExponent 3
  let E (a : ℕ) := power + ((t - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a)
  let L := power + (simsCommonFirstJointKeyExponent d r t + (P.sites.higherLeadingCost P.radixExponent +
    ∑ j ∈ Finset.range (3 - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)))
  let B := higmanExponent (m + 1) - m - m - ((m - d : ℕ) : ℝ) ^ 2 / 3
  let I := Finset.Icc 2 (min d r)
  have hg : gWith (fun H => Nonempty (P.Witness H)) (2 ^ m) ≤
      (t + t.choose 2) * (∑ a ∈ I, 2 ^ E a) + 2 ^ L :=
    gWith_simsJointMixedOuterProfile_le V S.binaryFirst S.binarySecond S.thirdLower
  have hc := (Nat.cast_le (α := ℝ)).mpr hg
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hc
  have hhigh (a) (ha : a ∈ I) : (2 : ℝ) ^ (E a) ≤ 2 ^ B := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact le_sub_iff_add_le.mpr (S.high_margin V (Finset.mem_Icc.mp ha).1 ((Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)))
  have hlow : (2 : ℝ) ^ L ≤ 2 ^ B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_sub_iff_add_le.mpr (S.jointTwo_margin V htwo))
  have hsum := Finset.sum_le_sum hhigh
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have ho := S.orderExponent_eq V
  have htm : t ≤ m := by dsimp [t]; omega
  have hcard : I.card ≤ m := by
    dsimp [I]
    rw [Nat.card_Icc]
    have := min_le_left d r
    omega
  have hchoices : (t + t.choose 2) * I.card + 1 ≤ (m + 1) ^ 3 := by
    have h := (Nat.choose_le_pow t 2).trans (Nat.pow_le_pow_left htm 2)
    have h' := Nat.mul_le_mul (Nat.add_le_add htm h) hcard
    nlinarith only [h']
  have hchoices' := (Nat.cast_le (α := ℝ)).mpr hchoices
  push_cast at hchoices'
  calc
    _ ≤ ((t : ℝ) + t.choose 2) * (∑ a ∈ I, (2 : ℝ) ^ (E a)) + 2 ^ L := hc
    _ ≤ ((t : ℝ) + t.choose 2) * (I.card * (2 : ℝ) ^ B) + 2 ^ B :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hlow
    _ = (((t : ℝ) + t.choose 2) * I.card + 1) * 2 ^ B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hchoices' (by positivity)


end SimsTerminalProjectionWindow

/-- A terminal profile satisfying the projection window at any third height at least two. -/
def HasSimsTerminalProjectionWindow (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : ℕ) (P : SimsOuterProfile m d 3), Nonempty (P.Witness G) ∧ SimsTerminalProjectionWindow P

theorem HasSimsTerminalMixedWindow.projection {G : FiniteGrp.{0}} (h : HasSimsTerminalMixedWindow m G) :
    HasSimsTerminalProjectionWindow m G := by
  obtain ⟨d, P, hW, S⟩ := h
  exact ⟨d, P, hW, S.toProjectionWindow⟩

/-- All third heights from two are summed once over a single set of outer profiles. -/
theorem gWith_simsTerminalProjectionWindow_le_higman (m : ℕ) :
    (gWith (HasSimsTerminalProjectionWindow m) (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m - m) :=
  gWith_simsTerminalProfileUnion_le_higman m (fun P => SimsTerminalProjectionWindow P) id (fun S => S.gWith_le)

/-- At third height two or three an intrinsic least-core chart in the rank window
is covered for every core size. -/
theorem terminalProjection_or_largeLeastCore_of_two_or_three {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    {P : SimsOuterProfile m d 3} (W : P.Witness G) (B : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = B.flag.length) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3) (htu : P.layout.layerSize 3 ≤ 3)
    (hz : 1024 ≤ m - d) (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d)) :
    HasSimsTerminalProjectionWindow m G ∨ HasSimsLargeLeastCoreProfile m G := by
  have ho := SimsTerminalProjectionWindow.orderExponent_eq_of_binary W h₁ h₂
  have hr : m - d = P.layout.layerSize 2 + P.layout.layerSize 3 := by omega
  by_cases hs : (P.layout.layerSize 3 - 1) * P.coreSize ≤ m - d + 8
  · exact Or.inl ⟨d, P, ⟨W⟩, h₁, h₂, ht, hz, hlo, hhi, SimsTerminalProjectionWindow.mixedCost_of_core hr hs⟩
  · have h : m - d + 8 < 2 * P.coreSize := by
      have hle := Nat.mul_le_mul_right P.coreSize (show P.layout.layerSize 3 - 1 ≤ 2 by omega)
      omega
    have hlarge : SimsLargeLeastCoreShape P := ⟨by omega, h₁, h₂, by omega, by omega⟩
    exact Or.inr ⟨⟨d, by omega⟩, ⟨⟨3, by omega⟩, le_rfl⟩, P, W, B, hlarge, hcore⟩


end Erdos1160.Higman

namespace Erdos1160

/-- The remaining middle-rank family excludes all terminal projection windows from height two. -/
def NonabelianMiddleRankAfterTerminalProjectionBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n + 1 →
    (gWith (fun G => NonabelianMiddleRankFamily n G ∧
      ¬ Higman.HasSimsLargeLeastCoreProfile n G ∧
      ¬ ((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
        Higman.HasSimsTerminalProjectionWindow n G)) (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)

theorem nonabelianMiddleRankPowerBound_of_terminalProjection_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterTerminalProjectionBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C + 2) :=
  nonabelianMiddleRankPowerBound_of_counted_family _ (fun n hn =>
    Higman.gWith_simsSmallCoreTails_or_family_le_higman hn _ (Higman.gWith_simsTerminalProjectionWindow_le_higman n)) h

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_terminalProjection_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_terminalProjection_remainder
