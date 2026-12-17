module

public import Erdos1160.HigmanSimsRankOneFourth
public import Erdos1160.HigmanSimsUnitTailUnion
import all Erdos1160.HigmanSimsUnitTailUnion
import all Erdos1160.HigmanSimsShallowJacobiChart
import Erdos1160.HigmanSimsBreadthFeasibility
import Erdos1160.HigmanSimsPositiveExcessCost
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Counting small-core Sims profiles with higher heights one and two
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d : ℕ} {P : SimsOuterProfile m d 4}

/-- A binary presentation at weights one and two with higher heights one and two. -/
structure SimsDoubleFourthShape (P : SimsOuterProfile m d 4) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  three : P.height 3 = 1
  four : P.height 4 = 2

namespace SimsDoubleFourthShape

private theorem size_le_height (i : ℕ) : P.layout.layerSize i ≤ P.height i := calc
  _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
  _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)

private theorem size_three (S : SimsDoubleFourthShape P) : P.layout.layerSize 3 = 1 := by
  have h := size_le_height (P := P) 3
  rw [S.three] at h
  by_contra! hn
  let : IsEmpty (Fin (P.layout.layerSize 3)) := ⟨fun j => by have := j.isLt; omega⟩
  have hz : P.height 3 = 0 := Finset.sum_of_isEmpty _
  have := S.three
  omega

private theorem binary_three (S : SimsDoubleFourthShape P) (j : Fin (P.layout.layerSize 3)) :
    P.radixExponent 3 j = 1 := by
  have hlo : 1 ≤ P.radixExponent 3 j := P.1.one_le_blocksFun _
  have hhi : P.radixExponent 3 j ≤ P.height 3 := Finset.single_le_sum (f := P.radixExponent 3)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have := S.three
  omega

private theorem past {i : ℕ} (hi : 4 < i) : P.height i = 0 := by
  let : IsEmpty (Fin (P.layout.layerSize i)) := ⟨fun j => by
    have h := P.2.1.val.property (P.layout.locate i j)
    rw [P.layout.locate_weight] at h
    omega⟩
  exact Finset.sum_of_isEmpty _

theorem orderExponent_eq (S : SimsDoubleFourthShape P) : m = d + P.layout.layerSize 2 + 3 := by
  have h := sum_simsRadixProfileHeight P.1 P.2.1
  change (∑ i ∈ Finset.Icc 1 4, P.height i) = m at h
  have hb (i) (hi : ∀ j, P.radixExponent i j = 1) : P.height i = P.layout.layerSize i := by
    change (∑ j, P.radixExponent i j) = _
    simp [hi]
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
  simp [hb 1 S.binaryFirst, hb 2 S.binarySecond, P.2.1.property, S.three, S.four] at h
  omega

/-- At total height two, either there is a single fourth mark or every fourth
radix is binary. Both cases have zero same-layer power cost. -/
private theorem four_same (S : SimsDoubleFourthShape P) (j : Fin (P.layout.layerSize 4)) :
    (P.layout.layerSize 4 - 1 - j.val) * (P.radixExponent 4 j - 1) = 0 := by
  by_cases h : P.layout.layerSize 4 ≤ 1
  · rw [show P.layout.layerSize 4 - 1 = 0 by omega]
    simp
  · have hsum : (∑ q, (P.radixExponent 4 q - 1)) = 2 - P.layout.layerSize 4 := by
      rw [Finset.sum_tsub_distrib _ (fun q _ => (show 1 ≤ P.radixExponent 4 q from P.1.one_le_blocksFun _))]
      change P.height 4 - (∑ _q : Fin (P.layout.layerSize 4), 1) = _
      simp [S.four]
    have hle := Finset.single_le_sum (f := fun q => P.radixExponent 4 q - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hsum] at hle
    rw [show P.radixExponent 4 j - 1 = 0 by omega, Nat.mul_zero]

theorem power (S : SimsDoubleFourthShape P) : simsPowerArrayExponent P.layout P.radixExponent 4 =
    d * (P.layout.layerSize 2 + 3) + 3 * P.layout.layerSize 2 + 2 := by
  classical
  have hr : P.height 2 = P.layout.layerSize 2 := by
    change (∑ j, P.radixExponent 2 j) = _
    simp [S.binarySecond]
  have hsame (i : ℕ) (hi : i ∈ Finset.Icc 1 4) (j : Fin (P.layout.layerSize i)) :
      (P.layout.layerSize i - 1 - j.val) * (P.radixExponent i j - 1) = 0 := by
    rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    interval_cases i
    · simp [S.binaryFirst]
    · simp [S.binarySecond]
    · simp [S.binary_three]
    · exact S.four_same j
  unfold simsPowerArrayExponent
  calc
    _ = ∑ i ∈ Finset.Icc 1 4, P.layout.layerSize i * ∑ j ∈ Finset.Ioc i 4, P.height j := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hsame i hi, Finset.sum_const_zero, Nat.add_zero]
      rfl
    _ = _ := by
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [show Finset.Ioc 1 4 = {2, 3, 4} by decide, show Finset.Ioc 2 4 = {3, 4} by decide,
        show Finset.Ioc 3 4 = {4} by decide, P.2.1.property, S.size_three, S.three, S.four, hr]
      ring

theorem higherLeading (S : SimsDoubleFourthShape P) :
    P.sites.higherLeadingCost P.radixExponent = 2 * P.coreSize := by
  unfold SimsCurrentSites.higherLeadingCost
  change (∑ p : SimsCurrentSites.Higher P.layout,
    (fun i => P.height (i + 1) * P.coreSize) (P.layout.weight p.val)) = _
  rw [SimsCurrentSites.sum_higher_by_weight 4 P.2.1.val.property (fun i => P.height (i + 1) * P.coreSize),
    show Finset.Icc 3 4 = {3, 4} by decide]
  simp [S.four, S.size_three, past (P := P) (by decide : 4 < 5)]

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

omit [Group.IsNilpotent G] in
private theorem actualHeight (i : ℕ) : (∑ j, W.chart.actual.radixExponent i j) = P.height i := by
  rw [W.radix]
  rfl

private theorem breadth_three (S : SimsDoubleFourthShape P) : P.sites.breadth W.chart.actual 3 = 1 := by
  let U : SimsCurrentWitness P.sites W.chart 1 :=
    { carrier := G
      chart := W.chart
      prior := ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
      boundedPower := W.boundedPower
      bounded := fun p q _ => W.boundedBracket p q
      second := W.second
      third := W.third }
  have hlo := U.successorHeight_le (by decide : 0 < 3)
  have hhi := (P.sites.breadth_le_min W.chart.actual (by decide : 0 < 3)).trans (min_le_left _ _)
  rw [actualHeight W, S.three] at hhi
  rw [actualHeight W, S.four] at hlo
  by_contra! hn
  have hz : P.sites.breadth W.chart.actual 3 = 0 := by omega
  simp [hz] at hlo

theorem excess (S : SimsDoubleFourthShape P) :
    (∑ j ∈ Finset.range (4 - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) +
        (d - P.coreSize).choose 2 =
      3 * (d.choose 2 - P.layout.layerSize 2) + 2 * Nat.card P.sites.Mixed := by
  have hb₄ := P.sites.breadth_eq_zero_of_successor W.chart.actual (by decide : 0 < 4)
    ((actualHeight W 5).trans (past (by decide)))
  have hcost (j : ℕ) := P.sites.positiveExcessCost_add_credit_of_lastWeight W.chart.actual 4 P.2.1.val.property j
  have e₁ := hcost 1
  have e₂ := hcost 2
  dsimp only at e₁ e₂
  simp only [show Finset.Ico 2 (4 - 1) = {2} by decide, show Finset.Ico 2 (4 - 2) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, ite_true, actualHeight W, P.2.1.property, S.three, S.four,
    S.breadth_three W, hb₄, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd,
    ← P.sites.card_mixed] at e₁ e₂
  rw [show Finset.range (4 - 2) = {0, 1} by decide]
  simp only [Finset.sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)), Finset.sum_singleton, Nat.reduceAdd]
  change P.sites.positiveExcessCost W.chart.actual 1 + (d - P.coreSize).choose 2 =
    (d.choose 2 - P.layout.layerSize 2) + Nat.card P.sites.Mixed * 2 at e₁
  change P.sites.positiveExcessCost W.chart.actual 2 = (d.choose 2 - P.layout.layerSize 2) * 2 at e₂
  omega

theorem exponent_add_credit (S : SimsDoubleFourthShape P) (a : ℕ) :
    simsPowerArrayExponent P.layout P.radixExponent 4 + W.jacobiBracketExponent a + (d - P.coreSize).choose 2 =
      simsJacobiFirstTableExponent d (P.layout.layerSize 2) a + d * (P.layout.layerSize 2 + 3) +
      3 * P.layout.layerSize 2 + 2 + 3 * (d.choose 2 - P.layout.layerSize 2) +
      2 * Nat.card P.sites.Mixed + 2 * P.coreSize := by
  have he := S.excess W
  rw [S.power, SimsOuterProfile.Witness.jacobiBracketExponent, P.2.1.property, S.higherLeading]
  omega

theorem exists_actionRank (S : SimsDoubleFourthShape P) :
    ∃ a ∈ Finset.Icc 2 (min d (P.layout.layerSize 2)), W.HasScalarJacobiRank a := by
  obtain ⟨a, ha, hW⟩ := W.exists_hasScalarJacobiRank S.binaryFirst S.binarySecond S.binary_three S.size_three
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ha
  have hn : a ≠ 1 := by
    rintro rfl
    have h := hW.fourth_height_le_one S.binary_three S.size_three
    have := S.four
    omega
  rw [P.2.1.property] at hhi
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hW⟩

private theorem firstTable_le_two_charge {d r a : ℕ} (ha : 2 ≤ a) (har : a ≤ r) (hrd : r ≤ d)
    (hr : r ≤ d.choose 2) (hgap : d + 2 * r ≤ (d - r).choose 2) :
    simsJacobiFirstTableExponent d r a + (d - 1).choose 2 + (d - 2).choose 2 ≤
      r * (d.choose 2 - r) + 2 * (d + 2 * r) := by
  have hj : (d - a).choose 3 + a * (d + 2 * r) + (d - 1).choose 2 + (d - 2).choose 2 ≤
      d.choose 3 + 2 * (d + 2 * r) := by
    induction a, ha using Nat.le_induction with
    | base =>
      have he : d = (d - 1) + 1 := by omega
      have he' : d - 1 = (d - 2) + 1 := by omega
      have hb := congrArg (fun u : ℕ => u.choose 3) he
      have hb' := congrArg (fun u : ℕ => u.choose 3) he'
      rw [Nat.choose_succ_succ] at hb hb'
      change d.choose 3 = (d - 1).choose 2 + (d - 1).choose 3 at hb
      change (d - 1).choose 3 = (d - 2).choose 2 + (d - 2).choose 3 at hb'
      omega
    | succ a _ ih =>
      have hi := ih (by omega)
      have he : d - a = d - (a + 1) + 1 := by omega
      have h := congrArg (fun u : ℕ => u.choose 3) he
      rw [Nat.choose_succ_succ] at h
      change (d - a).choose 3 = (d - (a + 1)).choose 2 + (d - (a + 1)).choose 3 at h
      have hf := hgap.trans (Nat.choose_le_choose 2 (by omega : d - r ≤ d - (a + 1)))
      rw [Nat.succ_mul]
      omega
  have ht := SimsShallowJacobiShape.firstTable_add_triples_le har (har.trans hrd) hr
  have hmul : a * (d + 2 * r) = a * (d + r) + a * r := by ring
  omega

/-- The size window retains the same one-third quadratic margin as the unit
tail of total height three. The rank-two savings already suffice after dropping
the one positive breadth credit. -/
theorem exponent_add_margin_le (S : SimsDoubleFourthShape P) {a z : ℕ}
    (hm : m = d + z) (hz : 1024 ≤ z) (hlo : 19 * z ≤ 10 * d) (hhi : 10 * d ≤ 21 * z)
    (hs : 2 * P.coreSize ≤ z + 8) (ha : 2 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    ((simsPowerArrayExponent P.layout P.radixExponent 4 + W.jacobiBracketExponent a : ℕ) : ℝ) +
      (z : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m := by
  let r := P.layout.layerSize 2
  let E := simsPowerArrayExponent P.layout P.radixExponent 4 + W.jacobiBracketExponent a
  have horder := S.orderExponent_eq
  have hzr : z = r + 3 := by dsimp [r]; omega
  have hrd : r ≤ d := by omega
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hlo' : 19 * (z : ℝ) ≤ 10 * d := by exact_mod_cast hlo
  have hhi' : 10 * (d : ℝ) ≤ 21 * z := by exact_mod_cast hhi
  have hzr' : (z : ℝ) = r + 3 := by exact_mod_cast hzr
  have hz0 : (0 : ℝ) ≤ z := by positivity
  have hzsq := mul_nonneg (sub_nonneg.mpr hz') hz0
  have hgap : d + 2 * r ≤ (d - r).choose 2 := by
    have hmul : (9 * (z : ℝ) / 10) * (9 * z / 10 - 1) ≤
        (d - (r : ℝ)) * (d - r - 1) := by apply mul_le_mul <;> linarith
    have h : (d : ℝ) + 2 * r ≤ ((d - r).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub hrd]
      nlinarith only [hmul, hhi', hzr', hz', hzsq]
    exact_mod_cast h
  have hrD : r ≤ d.choose 2 := by
    have h := Nat.choose_le_choose 2 (Nat.sub_le d r)
    omega
  have ht := firstTable_le_two_charge (r := r) ha har hrd hrD hgap
  have hF : 2 * Nat.card P.sites.Mixed ≤ (z + 8) * r := by
    have h : Nat.card P.sites.Mixed ≤ P.coreSize * r := by
      rw [P.sites.card_mixed]
      exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
    exact (Nat.mul_le_mul_left 2 h).trans ((Nat.mul_assoc 2 P.coreSize r).symm.le.trans (Nat.mul_le_mul_right _ hs))
  have he := S.exponent_add_credit W a
  change E + (d - P.coreSize).choose 2 = simsJacobiFirstTableExponent d r a +
    d * (r + 3) + 3 * r + 2 + 3 * (d.choose 2 - r) + 2 * Nat.card P.sites.Mixed + 2 * P.coreSize at he
  have hcap : E + (d - 1).choose 2 + (d - 2).choose 2 ≤
      z * (d.choose 2 - r) + d * z + 3 * r + 2 + 2 * (d + 2 * r) + (z + 8) * r + (z + 8) := by
    rw [← hzr] at he
    rw [show z * (d.choose 2 - r) = r * (d.choose 2 - r) + 3 * (d.choose 2 - r) by
      rw [hzr, Nat.add_mul]]
    omega
  have hE := (Nat.cast_le (α := ℝ)).mpr hcap
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrD,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_choose_two] at hE
  rw [show (r : ℝ) = z - 3 by linarith] at hE
  have hdsq : (19 * (z : ℝ) / 10) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [sq, sq]; apply mul_le_mul <;> linarith
  have hmsq : ((d : ℝ) + z) ^ 2 ≤ (31 * (z : ℝ) / 10) ^ 2 := by
    rw [sq, sq]; apply mul_le_mul <;> linarith
  have hdz := mul_le_mul_of_nonneg_right hhi' hz0
  have hcubic := mul_nonneg (sq_nonneg ((d : ℝ) - 2 * z)) (show 0 ≤ 4 * (d : ℝ) + z by positivity)
  change (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ _
  rw [hm]
  unfold higmanExponent
  push_cast
  nlinarith only [hE, hdsq, hmsq, hdz, hcubic, hzsq, hhi', hz']

/-- The class fibre at every action rank at least two has the same reserved margin. -/
theorem gWith_jacobiRank_le (S : SimsDoubleFourthShape P) {a z : ℕ}
    (hm : m = d + z) (hz : 1024 ≤ z) (hdlo : 19 * z ≤ 10 * d)
    (hdhi : 10 * d ≤ 21 * z) (hs : 2 * P.coreSize ≤ z + 8)
    (ha : 2 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    (gWith (fun H => ∃ V : P.Witness H, V.HasScalarJacobiRank a) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m - (z : ℝ) ^ 2 / 3) := by
  classical
  let T := {H : FiniteGrp.{0} | Nat.card H = 2 ^ m ∧ ∃ V : P.Witness H, V.HasScalarJacobiRank a}
  by_cases hT : T.Nonempty
  case neg =>
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    unfold gWith
    change ((Quotient.mk _ '' T).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨R, hR, V, _⟩ := hT
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent R := (IsPGroup.of_card hR).isNilpotent
  have hgroups := gWith_simsJacobiRankOuterProfile_le V a S.binarySecond S.size_three
  have hcast := (Nat.cast_le (α := ℝ)).mpr hgroups
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hcast
  exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_sub_iff_add_le.mpr (S.exponent_add_margin_le V hm hz hdlo hdhi hs ha har)))

end SimsDoubleFourthShape

/-- A realized profile with heights one and two in the small-core middle window. -/
def HasSimsSmallCoreDoubleFourth (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : ℕ) (P : SimsOuterProfile m d 4) (_W : P.Witness G), SimsDoubleFourthShape P ∧
    1024 ≤ m - d ∧ 19 * (m - d) ≤ 10 * d ∧ 10 * d ≤ 21 * (m - d) ∧ 2 * P.coreSize ≤ m - d + 8

private def HasDoubleFourthAtRank (m d a : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : SimsOuterProfile m d 4) (W : P.Witness G), SimsDoubleFourthShape P ∧
    2 * P.coreSize ≤ m - d + 8 ∧ a ≤ P.layout.layerSize 2 ∧ W.HasScalarJacobiRank a

variable {a : ℕ}

private theorem doubleFourthPair_le (hd : d ≤ m) (hz : 1024 ≤ m - d)
    (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d))
    (ha : 2 ≤ a) :
    (((m + 1) ^ 3 : ℕ) : ℝ) * gWith (HasDoubleFourthAtRank m d a) (2 ^ m) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let z := m - d
  let I := {P : SimsOuterProfile m d 4 // SimsDoubleFourthShape P ∧ 2 * P.coreSize ≤ z + 8 ∧
    a ≤ P.layout.layerSize 2}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : i.val.Witness G, W.HasScalarJacobiRank a
  let B := higmanExponent (m + 1) - m
  let C := (z : ℝ) ^ 2 / 3
  have hcount (i : I) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ (B - C) := by
    exact i.property.1.gWith_jacobiRank_le (by dsimp [z]; omega) hz hlo hhi i.property.2.1 ha i.property.2.2
  have hsum : gWith (HasDoubleFourthAtRank m d a) (2 ^ m) ≤ ∑ i, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨P, W, hP, hs, hr, hW⟩
    exact ⟨⟨P, hP, hs, hr⟩, W, hW⟩
  have hsum' : (gWith (HasDoubleFourthAtRank m d a) (2 ^ m) : ℝ) ≤ Nat.card I * 2 ^ (B - C) := calc
    _ ≤ ∑ i, (gWith (F i) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2 : ℝ) ^ (B - C) := Finset.sum_le_sum fun i _ => hcount i
    _ = _ := by simp [Nat.card_eq_fintype_card]
  have hI : Nat.card I ≤ Nat.card (SimsOuterProfile m d 4) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hbits := (Nat.mul_le_mul_left ((m + 1) ^ 3) hI).trans
    (card_simsUnitTailProfiles_mul_choices_le (by dsimp [z]; omega : m = d + z) hz hhi (by decide : 2 ≤ 2) (by omega))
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

/-- The unit tails and the doubled fourth layer share one Higman allowance.
The doubled layer uses the unused zero tail-length index in the profile union. -/
theorem gWith_simsSmallCoreUnitTail_or_doubleFourth_le_higman (m : ℕ) :
    (gWith (fun G => HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreDoubleFourth m G) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let T := {p : UnitTailTriple m // 1024 ≤ m - p.1.val ∧
    19 * (m - p.1.val) ≤ 10 * p.1.val ∧ 10 * p.1.val ≤ 21 * (m - p.1.val) ∧
    ((p.2.1.val = 0 ∧ 2 ≤ p.2.2.val) ∨
      (2 ≤ p.2.1.val ∧ p.2.1.val ≤ m - p.1.val ∧ 1 ≤ p.2.2.val))}
  let : Fintype T := Fintype.ofFinite _
  let F (p : T) := if p.val.2.1.val = 0 then HasDoubleFourthAtRank m p.val.1.val p.val.2.2.val
    else HasSmallUnitTailAtRank m p.val.1.val p.val.2.1.val p.val.2.2.val
  let B := higmanExponent (m + 1) - m
  let M := (m + 1) ^ 3
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have hp (p : T) : (gWith (F p) (2 ^ m) : ℝ) ≤ 2 ^ B / M := by
    obtain ⟨hz, hlo, hhi, hcase⟩ := p.property
    apply (le_div_iff₀ hM).mpr
    rw [mul_comm]
    rcases hcase with ⟨ht, ha⟩ | ⟨hl, hlz, ha⟩
    · simp only [F, ite_eq_left ht]
      exact doubleFourthPair_le (Nat.le_of_lt_succ p.val.1.isLt) hz hlo hhi ha
    · simp only [F, ite_eq_right (by omega : p.val.2.1.val ≠ 0)]
      exact smallUnitTailTriple_le (Nat.le_of_lt_succ p.val.1.isLt) hz hlo hhi hl hlz ha
  have hsum : gWith (fun G => HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreDoubleFourth m G)
      (2 ^ m) ≤ ∑ p, gWith (F p) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    intro G hG h
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    rcases h with ⟨d, l, P, W, hP, hs⟩ | ⟨d, P, W, S, hz, hlo, hhi, hs⟩
    · obtain ⟨a, ha, hW⟩ := hP.toSimsUnitTailShape.exists_actionRank W (by have := hP.tailLength; omega)
      have he := hP.toSimsUnitTailShape.orderExponent_eq
      have har := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
      let p : UnitTailTriple m := (⟨d, by omega⟩, ⟨l, by omega⟩, ⟨a, by omega⟩)
      have hl := hP.tailLength
      refine ⟨⟨p, hP.height, hP.lower, hP.upper, Or.inr ⟨hl, by dsimp [p]; omega, (Finset.mem_Icc.mp ha).1⟩⟩, ?_⟩
      simpa only [F, p, ite_eq_right (by omega : l ≠ 0)] using
        (show HasSmallUnitTailAtRank m d l a G from ⟨P, W, hP.toSimsUnitTailShape, hs, har, hW⟩)
    · obtain ⟨a, ha, hW⟩ := S.exists_actionRank W
      have he := S.orderExponent_eq
      have har := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
      let p : UnitTailTriple m := (⟨d, by omega⟩, ⟨0, by omega⟩, ⟨a, by omega⟩)
      refine ⟨⟨p, hz, hlo, hhi, Or.inl ⟨rfl, (Finset.mem_Icc.mp ha).1⟩⟩, ?_⟩
      simpa only [F, p, ite_eq_left rfl] using
        (show HasDoubleFourthAtRank m d a G from ⟨P, W, S, hs, har, hW⟩)
  have hcard : Nat.card T ≤ M := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (by
    change Nat.card (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) = _
    simp [M, pow_succ, Nat.mul_assoc])
  calc
    _ ≤ ∑ p, (gWith (F p) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : T, ((2 : ℝ) ^ B / M) := Finset.sum_le_sum fun p _ => hp p
    _ = (Nat.card T : ℝ) * (2 ^ B / M) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (M : ℝ) * (2 ^ B / M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsSmallCoreUnitTail_or_doubleFourth_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsSmallCoreUnitTail_or_doubleFourth_le_higman
