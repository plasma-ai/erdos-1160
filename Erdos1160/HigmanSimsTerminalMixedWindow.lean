module

public import Erdos1160.HigmanSimsMixedProjectionUnion
import all Erdos1160.HigmanSimsDoubleFourth
import Erdos1160.HigmanSimsPositiveExcessCost
import Erdos1160.HigmanSimsBreadthFeasibility
public import Erdos1160.HigmanSimsUnitTailJacobi
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# A middle-rank counting window for a terminal elementary third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d : ℕ} {P : SimsOuterProfile m d 3}

/-- A terminal third layer, with binary radices and at least three third marks. -/
structure SimsTerminalMixedWindow (P : SimsOuterProfile m d 3) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  thirdLower : 3 ≤ P.layout.layerSize 3
  heightBound : 1024 ≤ m - d
  lower : 19 * (m - d) ≤ 10 * d
  upper : 10 * d ≤ 21 * (m - d)
  mixedCost : 4 * ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed +
    P.layout.layerSize 2 * P.layout.layerSize 3) ≤ 4 * ((m - d + 8) * P.layout.layerSize 2) + (m - d) ^ 2

/-- A terminal third layer, with binary radices and at least two third marks. -/
structure SimsTerminalProjectionWindow (P : SimsOuterProfile m d 3) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  thirdLower : 2 ≤ P.layout.layerSize 3
  heightBound : 1024 ≤ m - d
  lower : 19 * (m - d) ≤ 10 * d
  upper : 10 * d ≤ 21 * (m - d)
  mixedCost : 4 * ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed +
    P.layout.layerSize 2 * P.layout.layerSize 3) ≤ 4 * ((m - d + 8) * P.layout.layerSize 2) + (m - d) ^ 2

theorem SimsTerminalMixedWindow.toProjectionWindow (S : SimsTerminalMixedWindow P) : SimsTerminalProjectionWindow P :=
  ⟨S.binaryFirst, S.binarySecond, (by have := S.thirdLower; omega), S.heightBound, S.lower, S.upper, S.mixedCost⟩

theorem SimsTerminalProjectionWindow.toMixedWindow (S : SimsTerminalProjectionWindow P) (ht : 3 ≤ P.layout.layerSize 3) :
    SimsTerminalMixedWindow P := ⟨S.binaryFirst, S.binarySecond, ht, S.heightBound, S.lower, S.upper, S.mixedCost⟩

namespace SimsTerminalProjectionWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsTerminalProjectionWindow P) (W : P.Witness G)

private theorem binary_height (i : ℕ) (hi : ∀ j, P.radixExponent i j = 1) : P.height i = P.layout.layerSize i := by
  change (∑ j, P.radixExponent i j) = _
  simp [hi]

include W in
theorem orderExponent_eq_of_binary (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) : m = d + P.layout.layerSize 2 + P.layout.layerSize 3 := by
  have h := sum_simsRadixProfileHeight P.1 P.2.1
  change (∑ i ∈ Finset.Icc 1 3, P.height i) = m at h
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simp [binary_height _ h₁, binary_height _ h₂,
    binary_height _ (W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl), P.2.1.property] at h
  omega

include S W in
theorem orderExponent_eq : m = d + P.layout.layerSize 2 + P.layout.layerSize 3 :=
  orderExponent_eq_of_binary W S.binaryFirst S.binarySecond

include S W in
theorem power : simsPowerArrayExponent P.layout P.radixExponent 3 =
    d * (P.layout.layerSize 2 + P.layout.layerSize 3) + P.layout.layerSize 2 * P.layout.layerSize 3 := by
  classical
  have h₃ := W.higher_radix_one_of_binaryFirst S.binaryFirst (u := 2) le_rfl
  have hsame (i : ℕ) (hi : i ∈ Finset.Icc 1 3) (j : Fin (P.layout.layerSize i)) :
      (P.layout.layerSize i - 1 - j.val) * (P.radixExponent i j - 1) = 0 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> simp [S.binaryFirst, S.binarySecond, h₃]
  unfold simsPowerArrayExponent
  calc
    _ = ∑ i ∈ Finset.Icc 1 3, P.layout.layerSize i * ∑ j ∈ Finset.Ioc i 3, P.height j := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hsame i hi, Finset.sum_const_zero, Nat.add_zero]
      rfl
    _ = _ := by
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [show Finset.Ioc 1 3 = {2, 3} by decide, show Finset.Ioc 2 3 = {3} by decide,
        binary_height _ S.binarySecond, binary_height _ h₃, P.2.1.property]

private theorem height_four : P.height 4 = 0 := by
  let : IsEmpty (Fin (P.layout.layerSize 4)) := ⟨fun j => by
    have h := P.2.1.val.property (P.layout.locate 4 j)
    rw [P.layout.locate_weight] at h
    omega⟩
  exact Finset.sum_of_isEmpty _

theorem higherLeading : P.sites.higherLeadingCost P.radixExponent = 0 := by
  unfold SimsCurrentSites.higherLeadingCost
  change (∑ p : SimsCurrentSites.Higher P.layout,
    (fun i => P.height (i + 1) * P.coreSize) (P.layout.weight p.val)) = _
  rw [SimsCurrentSites.sum_higher_by_weight 3 P.2.1.val.property (fun i => P.height (i + 1) * P.coreSize), show Finset.Icc 3 3 = {3} by decide]
  simp [height_four (P := P)]

include S W in
theorem excess : (∑ j ∈ Finset.range (3 - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) =
    P.layout.layerSize 3 * (d.choose 2 - P.layout.layerSize 2) := by
  have hheight (i : ℕ) : (∑ j, W.chart.actual.radixExponent i j) = P.height i := by rw [W.radix]; rfl
  have hb := P.sites.breadth_eq_zero_of_successor W.chart.actual (by decide : 0 < 3)
    ((hheight 4).trans height_four)
  have he := P.sites.positiveExcessCost_add_credit_of_lastWeight W.chart.actual 3 P.2.1.val.property 1
  dsimp only at he
  simp only [show Finset.Ico 2 (3 - 1) = ∅ by decide, Finset.sum_empty, hheight, P.2.1.property,
    binary_height _ (W.higher_radix_one_of_binaryFirst S.binaryFirst (u := 2) le_rfl), hb,
    Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at he
  simpa [Nat.mul_comm] using he

include S W in
theorem rawBracket : P.sites.sharpRadixExponent P.radixExponent P.breadth 3 =
    (d.choose 2 - P.layout.layerSize 2) * (P.layout.layerSize 2 + P.layout.layerSize 3) +
    Nat.card P.sites.Mixed * P.layout.layerSize 3 - (d - P.coreSize).choose 2 * P.breadth 2 := by
  have h₂ := binary_height _ S.binarySecond
  have h₃ := binary_height _ (W.higher_radix_one_of_binaryFirst S.binaryFirst (u := 2) le_rfl)
  unfold SimsCurrentSites.sharpRadixExponent
  dsimp only
  change (∑ j, P.radixExponent 2 j) = _ at h₂
  change (∑ j, P.radixExponent 3 j) = _ at h₃
  rw [P.sites.card_mixed]
  simp [show Finset.Ico 2 3 = {2} by decide, h₂, h₃, P.2.1.property,
    Nat.mul_add]

private theorem choose_bounds {d r z : ℕ} (hz : 1024 ≤ z) (hlo : 19 * z ≤ 10 * d) (hhi : 10 * d ≤ 21 * z)
    (hrz : r ≤ z) : d + 2 * r ≤ (d - r).choose 2 ∧ r ≤ d.choose 2 ∧ 2 * d ≤ d.choose 2 := by
  have hrd : r ≤ d := by omega
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hlo' : 19 * (z : ℝ) ≤ 10 * d := by exact_mod_cast hlo
  have hhi' : 10 * (d : ℝ) ≤ 21 * z := by exact_mod_cast hhi
  have hrz' : (r : ℝ) ≤ z := by exact_mod_cast hrz
  have hzsq := mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ (z : ℝ) by positivity)
  have hmul : (9 * (z : ℝ) / 10) * (9 * z / 10 - 1) ≤ (d - (r : ℝ)) * (d - r - 1) := by
    apply mul_le_mul <;> linarith
  have hgap : d + 2 * r ≤ (d - r).choose 2 := by
    have h : (d : ℝ) + 2 * r ≤ ((d - r).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub hrd]
      nlinarith only [hmul, hhi', hrz', hz', hzsq]
    exact_mod_cast h
  refine ⟨hgap, by have := Nat.choose_le_choose 2 (Nat.sub_le d r); omega, ?_⟩
  have h : 2 * (d : ℝ) ≤ (d.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    have hd : (5 : ℝ) ≤ d := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (d : ℝ) by positivity)]
  exact_mod_cast h

private theorem numeric_margin {d z r t E : ℕ} (hz : 1024 ≤ z) (hlo : 19 * z ≤ 10 * d)
    (hhi : 10 * d ≤ 21 * z) (hzr : z = r + t)
    (hE : (E : ℝ) ≤ (z : ℝ) * (d * (d - 1 : ℝ) / 2) + d * z +
      (z : ℝ) ^ 2 / 4 + 12 * r + 2 * d - (d - 1 : ℝ) * (d - 2 : ℝ) / 2 -
      (d - 2 : ℝ) * (d - 3 : ℝ) / 2) :
    (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ higmanExponent (d + z + 1) - (d + z) - (d + z) := by
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hlo' : 19 * (z : ℝ) ≤ 10 * d := by exact_mod_cast hlo
  have hhi' : 10 * (d : ℝ) ≤ 21 * z := by exact_mod_cast hhi
  have hrz : (r : ℝ) ≤ z := by exact_mod_cast (show r ≤ z by omega)
  have hz0 : (0 : ℝ) ≤ z := by positivity
  have hzsq := mul_nonneg (sub_nonneg.mpr hz') hz0
  have hdsq : (19 * (z : ℝ) / 10) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [sq, sq]; apply mul_le_mul <;> linarith
  have hmsq : ((d : ℝ) + z) ^ 2 ≤ (31 * (z : ℝ) / 10) ^ 2 := by
    rw [sq, sq]; apply mul_le_mul <;> linarith
  have hdz := mul_le_mul_of_nonneg_right hhi' hz0
  have hcubic := mul_nonneg (sq_nonneg ((d : ℝ) - 2 * z)) (show 0 ≤ 4 * (d : ℝ) + z by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [hE, hdsq, hmsq, hdz, hcubic, hzsq, hrz, hhi', hz']

/-- The core-size criterion implies the count criterion for all middle-layer splits. -/
theorem mixedCost_of_core (hz : m - d = P.layout.layerSize 2 + P.layout.layerSize 3)
    (hs : (P.layout.layerSize 3 - 1) * P.coreSize ≤ m - d + 8) :
    4 * ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed + P.layout.layerSize 2 * P.layout.layerSize 3) ≤
      4 * ((m - d + 8) * P.layout.layerSize 2) + (m - d) ^ 2 := by
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  have h : Nat.card P.sites.Mixed ≤ P.coreSize * r := by
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hF := (Nat.mul_le_mul_left (t - 1) h).trans ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right r hs))
  have hrt : 4 * (r * t) ≤ (m - d) ^ 2 := by
    rw [hz]
    change 4 * (r * t) ≤ (r + t) ^ 2
    have h' : 4 * ((r : ℤ) * t) ≤ (r + t : ℤ) ^ 2 := by nlinarith only [sq_nonneg ((r : ℤ) - t)]
    exact_mod_cast h'
  change 4 * ((t - 1) * Nat.card P.sites.Mixed + r * t) ≤ 4 * ((m - d + 8) * r) + (m - d) ^ 2
  omega

include S W in
theorem high_margin {a : ℕ} (ha : 2 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    let E := simsPowerArrayExponent P.layout P.radixExponent 3 + ((P.layout.layerSize 3 - 1) *
      Nat.card P.sites.Mixed + W.jacobiBracketExponent a)
    (E : ℝ) + ((m - d : ℕ) : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m - m := by
  intro E
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let z := m - d
  have ho := S.orderExponent_eq W
  have hm : m = d + z := by dsimp [z]; omega
  have hzr : z = r + t := by dsimp [r, t, z]; omega
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19 * z ≤ 10 * d := S.lower
  have hhi : 10 * d ≤ 21 * z := S.upper
  obtain ⟨hg, hrD, _⟩ := choose_bounds hz hlo hhi (show r ≤ z by omega)
  have ht := SimsDoubleFourthShape.firstTable_le_two_charge (r := r) ha har (by omega) hrD hg
  have he : E = d * z + r * t + ((t - 1) * Nat.card P.sites.Mixed +
      (simsJacobiFirstTableExponent d r a + t * (d.choose 2 - r))) := by
    dsimp only [E]
    rw [S.power W, SimsOuterProfile.Witness.jacobiBracketExponent, P.2.1.property,
      higherLeading, Nat.zero_add, S.excess W, hzr]
  have hcap : E + (d - 1).choose 2 + (d - 2).choose 2 ≤ z * (d.choose 2 - r) +
      d * z + (r * t + (t - 1) * Nat.card P.sites.Mixed) + 2 * (d + 2 * r) := by
    rw [show z * (d.choose 2 - r) = r * (d.choose 2 - r) + t * (d.choose 2 - r) by rw [hzr, Nat.add_mul]]
    omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hcap
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrD,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_choose_two] at hR
  have hmix : 4 * ((t - 1) * Nat.card P.sites.Mixed + r * t) ≤ 4 * ((z + 8) * r) + z ^ 2 := S.mixedCost
  have hmix' := (Nat.cast_le (α := ℝ)).mpr hmix
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hmix'
  have hh := numeric_margin hz hlo hhi hzr (E := E) (by nlinarith only [hR, hmix'])
  change (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ _
  conv_rhs => rw [hm]
  simpa only [Nat.cast_add] using hh

end SimsTerminalProjectionWindow

namespace SimsTerminalMixedWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsTerminalMixedWindow P) (W : P.Witness G)

include S W in
theorem orderExponent_eq : m = d + P.layout.layerSize 2 + P.layout.layerSize 3 :=
  S.toProjectionWindow.orderExponent_eq W

include S W in
theorem power : simsPowerArrayExponent P.layout P.radixExponent 3 =
    d * (P.layout.layerSize 2 + P.layout.layerSize 3) + P.layout.layerSize 2 * P.layout.layerSize 3 :=
  S.toProjectionWindow.power W

theorem higherLeading : P.sites.higherLeadingCost P.radixExponent = 0 :=
  SimsTerminalProjectionWindow.higherLeading (P := P)

include S W in
theorem excess : (∑ j ∈ Finset.range (3 - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) =
    P.layout.layerSize 3 * (d.choose 2 - P.layout.layerSize 2) :=
  S.toProjectionWindow.excess W

include S W in
theorem rawBracket : P.sites.sharpRadixExponent P.radixExponent P.breadth 3 =
    (d.choose 2 - P.layout.layerSize 2) * (P.layout.layerSize 2 + P.layout.layerSize 3) +
    Nat.card P.sites.Mixed * P.layout.layerSize 3 - (d - P.coreSize).choose 2 * P.breadth 2 :=
  S.toProjectionWindow.rawBracket W

theorem mixedCost_of_core (hz : m - d = P.layout.layerSize 2 + P.layout.layerSize 3)
    (hs : (P.layout.layerSize 3 - 1) * P.coreSize ≤ m - d + 8) :
    4 * ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed + P.layout.layerSize 2 * P.layout.layerSize 3) ≤
      4 * ((m - d + 8) * P.layout.layerSize 2) + (m - d) ^ 2 :=
  SimsTerminalProjectionWindow.mixedCost_of_core hz hs

include S W in
theorem high_margin {a : ℕ} (ha : 2 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    let E := simsPowerArrayExponent P.layout P.radixExponent 3 + ((P.layout.layerSize 3 - 1) *
      Nat.card P.sites.Mixed + W.jacobiBracketExponent a)
    (E : ℝ) + ((m - d : ℕ) : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m - m :=
  S.toProjectionWindow.high_margin W ha har

include S W in
theorem low_margin (htr : P.layout.layerSize 3 ≤ P.layout.layerSize 2) :
    let t := P.layout.layerSize 3
    let E := simsPowerArrayExponent P.layout P.radixExponent 3 +
      W.decomposableMixedBracketExponent t (P.coreSize + P.layout.layerSize 2 * t)
    (E : ℝ) + ((m - d : ℕ) : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m - m := by
  intro t E
  let r := P.layout.layerSize 2
  let z := m - d
  have ht : 3 ≤ t := S.thirdLower
  change t ≤ r at htr
  have ho := S.orderExponent_eq W
  have hm : m = d + z := by dsimp [z]; omega
  have hzr : z = r + t := by dsimp [r, t, z]; omega
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19 * z ≤ 10 * d := S.lower
  have hhi : 10 * d ≤ 21 * z := S.upper
  obtain ⟨_, hrD, hD⟩ := SimsTerminalProjectionWindow.choose_bounds hz hlo hhi (show r ≤ z by omega)
  have hs : P.coreSize ≤ d := Nat.le_of_lt_succ P.2.2.1.isLt
  have he : E = d * z + r * t +
      ((r ^ 2 + 2 * d * t + (r - t) * d.choose 2 + (P.coreSize + r * t)) + t * (d.choose 2 - r)) := by
    dsimp only [E]
    rw [S.power W, SimsOuterProfile.Witness.decomposableMixedBracketExponent, P.2.1.property,
      higherLeading, Nat.zero_add, S.excess W, hzr]
  have he' := (Nat.cast_inj (R := ℝ)).mpr he
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub hrD, Nat.cast_sub htr] at he'
  have hD' : 2 * (d : ℝ) ≤ (d.choose 2 : ℕ) := by exact_mod_cast hD
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hs' : (P.coreSize : ℝ) ≤ d := by exact_mod_cast hs
  have hcredit := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hD')
  have hcap : (E : ℝ) ≤ (z : ℝ) * (d.choose 2 : ℕ) - 3 * (d.choose 2 : ℕ) + d * z + r * z + 6 * d + P.coreSize := by
    rw [hzr] at he' ⊢
    push_cast only [Nat.cast_add] at he' ⊢
    nlinarith only [he', hcredit]
  rw [Nat.cast_choose_two] at hcap
  have hlo' : 19 * (z : ℝ) ≤ 10 * d := by exact_mod_cast hlo
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hrz : (r : ℝ) ≤ z := by exact_mod_cast (show r ≤ z by omega)
  have hdsq : (19 * (z : ℝ) / 10) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [sq, sq]; apply mul_le_mul <;> linarith
  have hhi' : 10 * (d : ℝ) ≤ 21 * z := by exact_mod_cast hhi
  have hz0 : (0 : ℝ) ≤ z := by positivity
  have hzsq := mul_nonneg (sub_nonneg.mpr hz') hz0
  have h := SimsTerminalProjectionWindow.numeric_margin hz hlo hhi hzr (E := E) (by
    nlinarith only [hcap, hs', hdsq, mul_le_mul_of_nonneg_right hrz hz0, hhi', hzsq, hz', (show 0 ≤ (r : ℝ) by positivity)])
  change (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ _
  conv_rhs => rw [hm]
  simpa only [Nat.cast_add] using h

include S in
/-- Sum the rank-one and higher-rank alternatives at a terminal profile. -/
theorem gWith_le :
    (gWith (fun H => Nonempty (P.Witness H)) (2 ^ m) : ℝ) ≤
      ((m : ℝ) + 1) ^ 3 * 2 ^ (higmanExponent (m + 1) - m - m - ((m - d : ℕ) : ℝ) ^ 2 / 3) := by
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
  let L := power + V.decomposableMixedBracketExponent t (P.coreSize + r * t)
  let B := higmanExponent (m + 1) - m - m - ((m - d : ℕ) : ℝ) ^ 2 / 3
  let I := Finset.Icc 2 (min d r)
  have ht : 3 ≤ t := S.thirdLower
  have h₃ := SimsTerminalProjectionWindow.binary_height _ (V.higher_radix_one_of_binaryFirst S.binaryFirst (u := 2) le_rfl)
  change P.height 3 = t at h₃
  have hg : gWith (fun H => Nonempty (P.Witness H)) (2 ^ m) ≤
      (t + t.choose 2) * (∑ a ∈ I, 2 ^ E a) + (if t ≤ r then 2 ^ L else 0) := by
    by_cases htr : t ≤ r
    · rw [ite_eq_left htr]
      have h := gWith_simsMixedProjectionOuterProfile_le V S.binaryFirst S.binarySecond (by omega)
      change _ ≤ (t + t.choose 2) * (∑ a ∈ I, 2 ^ E a) + 2 ^ L + (if t = 2 then _ else 0) at h
      simpa only [ite_eq_right (by omega : t ≠ 2), Nat.add_zero] using h
    · rw [ite_eq_right htr, Nat.add_zero]
      refine (gWith_le_of_order_cover ?_).trans (gWith_simsHighMixedProjectionOuterProfile_le V S.binarySecond)
      rintro H hH ⟨W⟩
      let : Group.IsNilpotent H := (IsPGroup.of_card hH).isNilpotent
      refine ⟨W, (W.high_or_low_mixedProjection S.binaryFirst S.binarySecond (by omega)).resolve_right ?_⟩
      intro h
      rcases h.rankOneMixedKey (by change 0 < t; omega) with hk | ⟨hw, _⟩
      · exact htr (exists_simsDecomposableLeadingCode hk.1).1
      · change t ≤ 2 at hw
        omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hg
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hc
  have hhigh (a) (ha : a ∈ I) : (2 : ℝ) ^ (E a) ≤ 2 ^ B := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact le_sub_iff_add_le.mpr (S.high_margin V (Finset.mem_Icc.mp ha).1 ((Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)))
  have hlow : ((if t ≤ r then 2 ^ L else 0 : ℕ) : ℝ) ≤ 2 ^ B := by
    by_cases htr : t ≤ r
    · rw [ite_eq_left htr, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_sub_iff_add_le.mpr (S.low_margin V htr))
    · rw [ite_eq_right htr, Nat.cast_zero]
      positivity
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
    _ ≤ ((t : ℝ) + t.choose 2) * (∑ a ∈ I, (2 : ℝ) ^ (E a)) + ((if t ≤ r then 2 ^ L else 0 : ℕ) : ℝ) := hc
    _ ≤ ((t : ℝ) + t.choose 2) * (I.card * (2 : ℝ) ^ B) + 2 ^ B :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hlow
    _ = (((t : ℝ) + t.choose 2) * I.card + 1) * 2 ^ B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hchoices' (by positivity)

end SimsTerminalMixedWindow

private theorem card_terminalProfiles_mul_choices_le {m d z : ℕ} (hm : m = d + z)
    (hz : 1024 ≤ z) (hd : 10 * d ≤ 21 * z) :
    (m + 1) ^ 4 * Nat.card (SimsOuterProfile m d 3) ≤ 2 ^ (z ^ 2 / 3) := by
  let j := z / 32
  have hblock (n : ℕ) (hn : 32 ≤ n) : 128 * n + 125 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  have hp := hblock j (by dsimp [j]; omega)
  have hm' : m + 1 ≤ 2 ^ j := by dsimp [j] at *; omega
  have hd' : d + 1 ≤ 2 ^ j := by omega
  have hk : d + 2 * (m - d) ≤ 5 * z := by omega
  have hsites : m ^ (d + 2 * (m - d)) ≤ 2 ^ (j * (5 * z)) := by
    refine (Nat.pow_le_pow_left (by omega : m ≤ 2 ^ j) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk)
  have hprof := card_simsOuterProfile_le (d := d) (by omega : 0 < m) (by decide : 3 ≤ 3)
  have hj : 32 * j ≤ z := by dsimp [j]; omega
  have hbits : j * 4 + (m - 1 + (m + 3 + (j + (j * (5 * z) + m)))) ≤ z ^ 2 / 3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have hm4 : m ≤ 4 * z := by omega
    have hsub := Nat.sub_le m 1
    have hsq := Nat.mul_le_mul_right z hj
    have hbase := Nat.mul_le_mul_right z hz
    nlinarith only [hj, hm4, hsub, hsq, hbase, hz]
  calc
    _ ≤ (2 ^ j) ^ 4 * (2 ^ (m - 1) * (2 ^ (m + 3) * (2 ^ j * (2 ^ (j * (5 * z)) * 2 ^ m)))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm' _) (hprof.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd' (Nat.mul_le_mul_right _ hsites)))))
    _ = 2 ^ (j * 4 + (m - 1 + (m + 3 + (j + (j * (5 * z) + m))))) := by
      rw [← pow_mul]
      simp only [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

/-- A finite group admits a terminal third-layer chart in the mixed projection window. -/
def HasSimsTerminalMixedWindow (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : ℕ) (P : SimsOuterProfile m d 3), Nonempty (P.Witness G) ∧ SimsTerminalMixedWindow P

/-- Count any subset of terminal profiles from its fixed-profile bound, using one
metadata sum over every generating rank. -/
theorem gWith_simsTerminalProfileUnion_le_higman (m : ℕ)
    (Q : ∀ {d}, SimsOuterProfile m d 3 → Prop)
    (hQ : ∀ {d} {P : SimsOuterProfile m d 3}, Q P → SimsTerminalProjectionWindow P)
    (hcount : ∀ {d} {P : SimsOuterProfile m d 3}, Q P →
      (gWith (fun H => Nonempty (P.Witness H)) (2 ^ m) : ℝ) ≤
        ((m : ℝ) + 1) ^ 3 * 2 ^ (higmanExponent (m + 1) - m - m - ((m - d : ℕ) : ℝ) ^ 2 / 3)) :
    (gWith (fun G => ∃ (d : ℕ) (P : SimsOuterProfile m d 3), Nonempty (P.Witness G) ∧ Q P) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m - m) := by
  classical
  let D := {d : Fin (m + 1) // 1024 ≤ m - d.val ∧ 10 * d.val ≤ 21 * (m - d.val)}
  let : Fintype D := Fintype.ofFinite _
  let F (d : D) (G : FiniteGrp.{0}) := ∃ P : SimsOuterProfile m d.val.val 3, Q P ∧ Nonempty (P.Witness G)
  let B := higmanExponent (m + 1) - m - m
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hrank (i : D) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ B / (m + 1) := by
    let d := i.val.val
    let z := m - d
    let C := (z : ℝ) ^ 2 / 3
    let I := {P : SimsOuterProfile m d 3 // Q P}
    let : Fintype I := Fintype.ofFinite _
    let K (j : I) (G : FiniteGrp.{0}) := Nonempty (j.val.Witness G)
    have hd : d ≤ m := Nat.le_of_lt_succ i.val.isLt
    have hbits := (Nat.mul_le_mul_left ((m + 1) ^ 4) (show Nat.card I ≤ Nat.card (SimsOuterProfile m d 3) from
      Nat.card_le_card_of_injective _ Subtype.val_injective)).trans
      (card_terminalProfiles_mul_choices_le (show m = d + z by dsimp [z]; omega) i.property.1 i.property.2)
    have hcast : ((m : ℝ) + 1) ^ 4 * Nat.card I ≤ (2 : ℝ) ^ C := by
      have h : ((m : ℝ) + 1) ^ 4 * Nat.card I ≤ (2 : ℝ) ^ (z ^ 2 / 3) := by exact_mod_cast hbits
      rw [← Real.rpow_natCast (2 : ℝ) (z ^ 2 / 3)] at h
      apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      exact_mod_cast Nat.div_mul_le_self (z ^ 2) 3
    have hsum : gWith (F i) (2 ^ m) ≤ ∑ j : I, gWith (K j) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨P, S, W⟩
      exact ⟨⟨P, S⟩, W⟩
    have hcount (j : I) : (gWith (K j) (2 ^ m) : ℝ) ≤ ((m : ℝ) + 1) ^ 3 * 2 ^ (B - C) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hcount j.property
    apply (le_div_iff₀ hM).mpr
    calc
      _ ≤ (∑ j : I, (gWith (K j) (2 ^ m) : ℝ)) * (m + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hM.le
      _ ≤ (∑ _ : I, ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (B - C)) * (m + 1) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => hcount j) hM.le
      _ = (((m : ℝ) + 1) ^ 4 * Nat.card I) * 2 ^ (B - C) := by simp [Nat.card_eq_fintype_card]; ring
      _ ≤ 2 ^ C * 2 ^ (B - C) := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
  have hcover : gWith (fun G => ∃ (d : ℕ) (P : SimsOuterProfile m d 3), Nonempty (P.Witness G) ∧ Q P) (2 ^ m) ≤ ∑ i : D, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG ⟨d, P, ⟨W⟩, S⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    have ho := (hQ S).orderExponent_eq W
    exact ⟨⟨⟨d, by omega⟩, (hQ S).heightBound, (hQ S).upper⟩, P, S, ⟨W⟩⟩
  have hD : Nat.card D ≤ m + 1 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (Nat.card_fin _)
  calc
    _ ≤ ∑ i : D, (gWith (F i) (2 ^ m) : ℝ) := by exact_mod_cast hcover
    _ ≤ ∑ _ : D, ((2 : ℝ) ^ B / (m + 1)) := Finset.sum_le_sum fun i _ => hrank i
    _ = (Nat.card D : ℝ) * (2 ^ B / (m + 1)) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ((m : ℝ) + 1) * (2 ^ B / (m + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

/-- Sum every chart and generating rank, retaining a further linear allowance. -/
theorem gWith_simsTerminalMixedWindow_le_higman (m : ℕ) :
    (gWith (HasSimsTerminalMixedWindow m) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m - m) :=
  gWith_simsTerminalProfileUnion_le_higman m (fun P => SimsTerminalMixedWindow P)
    (fun S => S.toProjectionWindow) (fun S => S.gWith_le)

/-- At terminal third height two and critical generating rank, the common-second
charge already exceeds the adjacent-exponent allowance before metadata. -/
theorem terminalTwo_commonSecond_exceeds {z s : ℕ} (hz : 3 ≤ z) :
    let d := 2 * z
    let r := z - 2
    let E : ℕ := d * z + r * 2 + (r ^ 2 + 2 * d + (r - 1) * d.choose 2 + (r + s * 2)) +
      2 * (d.choose 2 - r)
    higmanExponent (3 * z + 1) - 3 * z < (E : ℝ) := by
  intro d r E
  have hz' : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hrD : r ≤ d.choose 2 := by
    have h : (r : ℝ) ≤ (d.choose 2 : ℕ) := by
      dsimp [d, r]
      rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 2 ≤ z)]
      push_cast
      nlinarith only [sq_nonneg ((z : ℝ) - 1)]
    exact_mod_cast h
  have he : (E : ℝ) = 2 * (z : ℝ) ^ 3 + 2 * z + 2 + 2 * s := by
    dsimp only [E]
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub hrD,
      Nat.cast_sub (show 1 ≤ r by dsimp [r]; omega), Nat.cast_choose_two]
    dsimp only [d, r]
    rw [Nat.cast_sub (by omega : 2 ≤ z)]
    push_cast
    ring
  rw [he]
  unfold higmanExponent
  push_cast
  nlinarith only [sq_nonneg (z : ℝ), hz', (show 0 ≤ (s : ℝ) by positivity)]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsTerminalMixedWindow_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsTerminalMixedWindow_le_higman
