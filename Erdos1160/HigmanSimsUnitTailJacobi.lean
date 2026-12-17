module

public import Erdos1160.HigmanSimsJacobiRankProfile
public import Erdos1160.Hypotheses
import all Erdos1160.HigmanSimsShallowJacobiChart
import Erdos1160.HigmanSimsBreadthFeasibility
import Erdos1160.HigmanSimsPositiveExcessCost
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
meta import Lean.Elab.Tactic.Omega

/-!
# Exact scalar Jacobi costs for consecutive unit tails
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d l : ℕ} {P : SimsOuterProfile m d (l + 2)}

/-- The first two layers have binary radix exponents and the next `l`
consecutive layers each have total height one. -/
structure SimsUnitTailShape (P : SimsOuterProfile m d (l + 2)) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  tail : ∀ i, 3 ≤ i → i ≤ l + 2 → P.height i = 1

namespace SimsUnitTailShape

private theorem layerSize_eq_one (S : SimsUnitTailShape P) {i : ℕ} (hi : 3 ≤ i) (hc : i ≤ l + 2) :
    P.layout.layerSize i = 1 := by
  have hs : P.layout.layerSize i ≤ P.height i := calc
    _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)
  have hh := S.tail i hi hc
  by_contra! hn
  have hz : P.layout.layerSize i = 0 := by omega
  let : IsEmpty (Fin (P.layout.layerSize i)) := ⟨fun j => by have := j.isLt; omega⟩
  have : P.height i = 0 := Finset.sum_of_isEmpty _
  omega

private theorem all_binary (S : SimsUnitTailShape P) {i : ℕ} (hi : i ∈ Finset.Icc 1 (l + 2))
    (j : Fin (P.layout.layerSize i)) : P.radixExponent i j = 1 := by
  rcases Finset.mem_Icc.mp hi with ⟨hi, hc⟩
  rcases eq_or_lt_of_le hi with rfl | hi
  · exact S.binaryFirst _
  rcases eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | hi
  · exact S.binarySecond _
  have hlo : 1 ≤ P.radixExponent i j := P.1.one_le_blocksFun _
  have hhi : P.radixExponent i j ≤ P.height i := Finset.single_le_sum (f := P.radixExponent i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [S.tail i hi hc] at hhi
  omega

private theorem tail_triangle (l : ℕ) :
    (∑ j ∈ Finset.range l, (l - 1 - j)) = l.choose 2 := by
  rw [Finset.sum_range_reflect (fun j => j), Finset.sum_range_id, Nat.choose_two_right]

private theorem tail_past {i : ℕ} (hi : l + 2 < i) : P.height i = 0 := by
  let : IsEmpty (Fin (P.layout.layerSize i)) := ⟨fun j => by
    have h := P.2.1.val.property (P.layout.locate i j)
    rw [P.layout.locate_weight] at h
    omega⟩
  exact Finset.sum_of_isEmpty _

private theorem sum_heavier (S : SimsUnitTailShape P) {i : ℕ} (hi : 2 ≤ i) :
    (∑ j ∈ Finset.Ioc i (l + 2), P.height j) = l + 2 - i := by
  have h := Finset.sum_congr (s₁ := Finset.Ioc i (l + 2)) rfl (fun j hj =>
    S.tail j (hi.trans_lt (Finset.mem_Ioc.mp hj).1) (Finset.mem_Ioc.mp hj).2)
  simpa using h

private theorem sum_Icc_tail (f : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc 3 (l + 2), f i) = ∑ j ∈ Finset.range l, f (3 + j) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp

private theorem sum_Icc_succ (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ l + 2) :
    (∑ j ∈ Finset.Icc i (l + 2), f j) = f i + ∑ j ∈ Finset.Icc (i + 1) (l + 2), f j := by
  rw [show Finset.Icc i (l + 2) = insert i (Finset.Icc (i + 1) (l + 2)) by
    ext j; simp; omega, Finset.sum_insert (by simp)]

/-- The power cost is the number of pairs of marks in distinct layers. -/
theorem power (S : SimsUnitTailShape P) : simsPowerArrayExponent P.layout P.radixExponent (l + 2) =
    d * (P.layout.layerSize 2 + l) + P.layout.layerSize 2 * l + l.choose 2 := by
  classical
  let f (i : ℕ) := P.layout.layerSize i * ∑ j ∈ Finset.Ioc i (l + 2), P.height j
  have hcost : simsPowerArrayExponent P.layout P.radixExponent (l + 2) = ∑ i ∈ Finset.Icc 1 (l + 2), f i := by
    unfold simsPowerArrayExponent
    apply Finset.sum_congr rfl
    intro i hi
    simp [S.all_binary hi, f, SimsOuterProfile.height, simsRadixProfileHeight, SimsOuterProfile.radixExponent]
  have h₂ : P.height 2 = P.layout.layerSize 2 := by
    change (∑ t, P.radixExponent 2 t) = _
    simp [S.binarySecond]
  have h₁ : f 1 = d * (P.layout.layerSize 2 + l) := by
    unfold f
    rw [P.2.1.property, show Finset.Ioc 1 (l + 2) = insert 2 (Finset.Ioc 2 (l + 2)) by
      ext j; simp; omega, Finset.sum_insert (by simp), h₂, S.sum_heavier (by decide)]
    simp
  have h₂' : f 2 = P.layout.layerSize 2 * l := by simp [f, S.sum_heavier (le_refl 2)]
  have htail : (∑ i ∈ Finset.Icc 3 (l + 2), f i) = l.choose 2 := by
    rw [sum_Icc_tail, ← tail_triangle]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    dsimp only [f]
    rw [S.layerSize_eq_one (by omega) (by omega), S.sum_heavier (by omega), one_mul]
    omega
  rw [hcost, sum_Icc_succ f 1 (by omega), sum_Icc_succ f 2 (by omega), h₁, h₂', htail, Nat.add_assoc]

private theorem sum_before_last (l a : ℕ) :
    (∑ j ∈ Finset.range l, if j + 1 < l then a else 0) = (l - 1) * a := by
  cases l with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_one_lt_add_one_iff, lt_irrefl, ite_false, add_zero, Nat.add_succ_sub_one]
    calc _ = ∑ _j ∈ Finset.range n, a := Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
         _ = _ := by simp

/-- Each of the nonterminal tail layers contributes one higher leading row per core mark. -/
theorem higherLeading (S : SimsUnitTailShape P) :
    P.sites.higherLeadingCost P.radixExponent = (l - 1) * P.coreSize := by
  unfold SimsCurrentSites.higherLeadingCost
  change (∑ p : SimsCurrentSites.Higher P.layout, (fun j => P.height (j + 1) * P.coreSize) (P.layout.weight p.val)) = _
  rw [SimsCurrentSites.sum_higher_by_weight (l + 2) P.2.1.val.property (fun j => P.height (j + 1) * P.coreSize), sum_Icc_tail,
    ← sum_before_last]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [S.layerSize_eq_one (by omega) (by omega), one_mul]
  by_cases h : j + 1 < l
  · rw [ite_eq_left h, S.tail _ (by omega) (by omega), one_mul]
  · rw [ite_eq_right h, tail_past (by omega), zero_mul]

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

omit [Group.IsNilpotent G] in
private theorem actualHeight (i : ℕ) : (∑ t, W.chart.actual.radixExponent i t) = P.height i := by
  rw [W.radix]
  rfl

private theorem breadth_eq_one {i : ℕ} (hi : 0 < i) (hh : P.height (i + 1) = 1) :
    P.sites.breadth W.chart.actual i = 1 := by
  let U : SimsCurrentWitness P.sites W.chart 1 :=
    { carrier := G
      chart := W.chart
      prior := ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
      boundedPower := W.boundedPower
      bounded := fun p q _ => W.boundedBracket p q
      second := W.second
      third := W.third }
  have hlo := U.successorHeight_le hi
  have hhi := (P.sites.breadth_le_min W.chart.actual hi).trans (min_le_right _ _)
  rw [actualHeight W, hh] at hlo hhi
  by_contra! hn
  have hz : P.sites.breadth W.chart.actual i = 0 := by omega
  simp [hz] at hlo

private theorem excess_step (S : SimsUnitTailShape P) {j : ℕ} (hj : j < l) :
    P.sites.positiveExcessCost W.chart.actual (j + 1) +
        (if j + 1 < l then (d - P.coreSize).choose 2 else 0) =
      (d.choose 2 - P.layout.layerSize 2) +
        (if j + 1 < l then Nat.card P.sites.Mixed else 0) + (l - 2 - j) * P.coreSize := by
  have he := P.sites.positiveExcessCost_add_credit_of_lastWeight W.chart.actual (l + 2) P.2.1.val.property (j + 1)
  dsimp only at he
  simp only [actualHeight W, P.2.1.property] at he
  rw [S.tail _ (by omega) (by omega), Nat.mul_one] at he
  by_cases h : j + 1 < l
  · have hbr := breadth_eq_one W (by omega : 0 < 2 + (j + 1)) (S.tail _ (by omega) (by omega))
    rw [hbr, Nat.mul_one, Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < l + 2 - (j + 1))] at he
    simp only [ite_eq_left h]
    rw [he, Nat.add_assoc (d.choose 2 - P.layout.layerSize 2) _ _]
    congr 1
    rw [ite_eq_left rfl, S.tail _ (by omega) (by omega), Nat.mul_one, P.sites.card_mixed]
    congr 1
    calc
      _ = ∑ _i ∈ Finset.Ico 3 (l + 2 - (j + 1)), P.coreSize := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hi
        rw [ite_eq_right (by omega : i ≠ 2), S.layerSize_eq_one ha (by omega), S.tail _ (by omega) (by omega)]
        simp
      _ = _ := by simp; omega
  · have hz := P.sites.breadth_eq_zero_of_successor W.chart.actual (by omega : 0 < 2 + (j + 1))
      ((actualHeight W _).trans (tail_past (by omega)))
    rw [hz, Nat.mul_zero, Finset.Ico_eq_empty_of_le (by omega : l + 2 - (j + 1) ≤ 2), Finset.sum_empty] at he
    simpa [h, show l - 2 - j = 0 by omega] using he

/-- The positive-excess rows retain one outside-pair breadth credit at each nonterminal tail layer. -/
theorem excess (S : SimsUnitTailShape P) :
    (∑ j ∈ Finset.range l, P.sites.positiveExcessCost W.chart.actual (j + 1)) +
        (l - 1) * (d - P.coreSize).choose 2 =
      l * (d.choose 2 - P.layout.layerSize 2) + (l - 1) * Nat.card P.sites.Mixed +
        (l - 1).choose 2 * P.coreSize := by
  have he := Finset.sum_congr (s₁ := Finset.range l) rfl (fun j hj => S.excess_step W (Finset.mem_range.mp hj))
  simp only [Finset.sum_add_distrib, sum_before_last, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul] at he
  rw [he]
  congr 2
  cases l with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ]
    simp only [show n + 1 - 2 - n = 0 by omega, add_zero, Nat.add_succ_sub_one]
    convert tail_triangle n using 2
    omega

/-- The radix composition records the two binary initial ranks and the full unit tail. -/
theorem orderExponent_eq (S : SimsUnitTailShape P) : m = d + P.layout.layerSize 2 + l := by
  have hh := sum_simsRadixProfileHeight P.1 P.2.1
  change (∑ i ∈ Finset.Icc 1 (l + 2), P.height i) = m at hh
  have ht : (∑ i ∈ Finset.Icc 3 (l + 2), P.height i) = l := by
    have h := Finset.sum_congr (s₁ := Finset.Icc 3 (l + 2)) rfl (fun i hi =>
      S.tail i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
    simpa using h
  have h₁ : P.height 1 = d := by
    change (∑ t, P.radixExponent 1 t) = d
    simp [S.binaryFirst, P.2.1.property]
  have h₂ : P.height 2 = P.layout.layerSize 2 := by
    change (∑ t, P.radixExponent 2 t) = _
    simp [S.binarySecond]
  rw [sum_Icc_succ P.height 1 (by omega), sum_Icc_succ P.height 2 (by omega), ht, h₁, h₂] at hh
  omega

/-- The fixed-profile group exponent and its outside credits have an exact
formula in the ranks, tail length, and number of nondefining mixed sites. -/
theorem exponent_add_credit (S : SimsUnitTailShape P) (a : ℕ) :
    (simsPowerArrayExponent P.layout P.radixExponent (l + 2) + W.jacobiBracketExponent a) +
        (l - 1) * (d - P.coreSize).choose 2 =
      simsJacobiFirstTableExponent d (P.layout.layerSize 2) a + d * (P.layout.layerSize 2 + l) +
        P.layout.layerSize 2 * l + l.choose 2 + l * (d.choose 2 - P.layout.layerSize 2) +
        (l - 1) * Nat.card P.sites.Mixed + l.choose 2 * P.coreSize := by
  have hp := S.power
  have hh := S.higherLeading
  have hx := S.excess W
  have hc : l.choose 2 = l - 1 + (l - 1).choose 2 := by
    cases l with
    | zero => decide
    | succ n => simp [Nat.choose_succ_succ]
  have hs := congrArg (fun b => b * P.coreSize) hc
  rw [Nat.add_mul] at hs
  unfold SimsOuterProfile.Witness.jacobiBracketExponent
  rw [P.2.1.property, show l + 2 - 2 = l by omega]
  omega

/-- Once each further increase in rank forces enough new Jacobi triples,
the rank-one first-table budget dominates all positive ranks. -/
theorem firstTable_le_one_charge {d r a : ℕ} (ha : 1 ≤ a) (har : a ≤ r) (hrd : r ≤ d)
    (hr : r ≤ d.choose 2) (hgap : d + 2 * r ≤ (d - r).choose 2) :
    simsJacobiFirstTableExponent d r a + (d - 1).choose 2 ≤ r * (d.choose 2 - r) + d + 2 * r := by
  have hj : (d - a).choose 3 + a * (d + 2 * r) + (d - 1).choose 2 ≤ d.choose 3 + (d + 2 * r) := by
    induction a, ha using Nat.le_induction with
    | base =>
      have he : d = (d - 1) + 1 := by omega
      have h := congrArg (fun u : ℕ => u.choose 3) he
      rw [Nat.choose_succ_succ] at h
      change d.choose 3 = (d - 1).choose 2 + (d - 1).choose 3 at h
      rw [one_mul]
      omega
    | succ a ha ih =>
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

private theorem real_window {E d r l s z : ℝ} (hz : 1024 ≤ z) (hzr : z = r + l)
    (hdlo : 19 * z ≤ 10 * d) (hdhi : 10 * d ≤ 21 * z) (hl : 2 ≤ l) (hr : 0 ≤ r)
    (hsmall : 2 * s ≤ z + 8)
    (hE : E + (l - 1) * ((d - s) * (d - s - 1) / 2) + (d - 1) * (d - 2) / 2 ≤
      z * (d * (d - 1) / 2 - r) + d * z + r * l + l * (l - 1) / 2 + d + 2 * r +
      (l - 1) * (s * r) + l * (l - 1) / 2 * s) :
    E + z ^ 2 / 3 ≤ 2 / 27 * (d + z) ^ 3 - 2 / 9 * (d + z) ^ 2 - 13 / 9 * (d + z) - 58 / 27 := by
  have hz0 : 0 ≤ z := by linarith
  have hQ : (7 * z / 5 - 4) * (7 * z / 5 - 5) ≤ (d - s) * (d - s - 1) := by
    apply mul_le_mul <;> linarith
  have hF : s * (r + l / 2) ≤ (z / 2 + 4) * z := by
    apply mul_le_mul <;> linarith
  have hcredit : 9 * z ^ 2 / 20 + 4 * z ≤ (d - s) * (d - s - 1) / 2 - s * (r + l / 2) := by
    nlinarith only [hQ, hF, mul_nonneg (by linarith : 0 ≤ z - 1024) hz0, hz]
  have hcharge := mul_le_mul_of_nonneg_left hcredit (by linarith : 0 ≤ l - 1)
  have hpair : r * l + l * (l - 1) / 2 + z * l ≤ 4 * z * (l - 1) := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ l) (by linarith : 0 ≤ z - r - (l - 1) / 2),
      mul_nonneg hz0 (by linarith : 0 ≤ l - 2)]
  have hreserve := mul_nonneg (sq_nonneg z) (by linarith : 0 ≤ l - 2)
  have hcubic := mul_nonneg (sq_nonneg (d - 2 * z)) (by linarith : 0 ≤ 4 * d + z)
  have hzr' := congrArg (fun x : ℝ => z * x) hzr
  nlinarith only [hE, hcharge, hpair, hreserve, hcubic, hzr', sq_nonneg (10 * d - 17 * z), hdhi,
    hr, hz, hzr, hl, mul_nonneg (by linarith : 0 ≤ z - 1024) hz0]

/-- A middle-rank window with a small core leaves one third of the square
of the total height after layer one for metadata and rank choices. -/
theorem exponent_add_margin_le (S : SimsUnitTailShape P) {a z : ℕ}
    (hzr : z = P.layout.layerSize 2 + l) (hz : 1024 ≤ z) (hdlo : 19 * z ≤ 10 * d)
    (hdhi : 10 * d ≤ 21 * z) (hl : 2 ≤ l) (hs : 2 * P.coreSize ≤ z + 8)
    (ha : 1 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    ((simsPowerArrayExponent P.layout P.radixExponent (l + 2) + W.jacobiBracketExponent a : ℕ) : ℝ) +
        (z : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m := by
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let F := Nat.card P.sites.Mixed
  let E := simsPowerArrayExponent P.layout P.radixExponent (l + 2) + W.jacobiBracketExponent a
  have hrz : r ≤ z := by change z = r + l at hzr; omega
  have hrd : r ≤ d := by omega
  have hsd : s ≤ d := by change 2 * s ≤ z + 8 at hs; omega
  have hF : F ≤ s * r := by
    unfold F
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hdlo' : 19 * (z : ℝ) ≤ 10 * d := by exact_mod_cast hdlo
  have hdhi' : 10 * (d : ℝ) ≤ 21 * z := by exact_mod_cast hdhi
  have hrz' : (r : ℝ) ≤ z := by exact_mod_cast hrz
  have hgap : d + 2 * r ≤ (d - r).choose 2 := by
    have hmul : (9 * (z : ℝ) / 10) * (9 * z / 10 - 1) ≤
        (d - (r : ℝ)) * (d - r - 1) := by
      apply mul_le_mul <;> linarith
    have h : (d : ℝ) + 2 * r ≤ ((d - r).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub hrd]
      nlinarith only [hmul, hdhi', hrz', hz', mul_nonneg (by linarith : 0 ≤ (z : ℝ) - 1024)
        (by positivity : 0 ≤ (z : ℝ))]
    exact_mod_cast h
  have hrD : r ≤ d.choose 2 := by
    have h := Nat.choose_le_choose 2 (Nat.sub_le d r)
    omega
  have ht := firstTable_le_one_charge ha har hrd hrD hgap
  have he := S.exponent_add_credit W a
  change E + (l - 1) * (d - s).choose 2 = simsJacobiFirstTableExponent d r a +
    d * (r + l) + r * l + l.choose 2 + l * (d.choose 2 - r) + (l - 1) * F + l.choose 2 * s at he
  have hm : m = d + z := by rw [S.orderExponent_eq, hzr, Nat.add_assoc]
  have hcap : E + (l - 1) * (d - s).choose 2 + (d - 1).choose 2 ≤
      z * (d.choose 2 - r) + d * z + r * l + l.choose 2 + d + 2 * r +
        (l - 1) * (s * r) + l.choose 2 * s := by
    have hF' := Nat.mul_le_mul_left (l - 1) hF
    change z = r + l at hzr
    change simsJacobiFirstTableExponent d r a + (d - 1).choose 2 ≤ r * (d.choose 2 - r) + d + 2 * r at ht
    rw [he, hzr, Nat.add_mul]
    nlinarith only [ht, hF']
  have hE := (Nat.cast_le (α := ℝ)).mpr hcap
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrD,
    Nat.cast_sub hsd, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_choose_two] at hE
  have h := real_window (l := (l : ℝ)) (s := (s : ℝ)) (r := (r : ℝ)) (d := (d : ℝ)) (z := (z : ℝ)) hz' (by exact_mod_cast hzr) hdlo' hdhi' (by exact_mod_cast hl)
    (by positivity : 0 ≤ (r : ℝ)) (by exact_mod_cast hs) (E := (E : ℝ)) (by
      convert hE using 1 <;> ring)
  change (E : ℝ) + (z : ℝ)^2 / 3 ≤ _
  rw [hm]
  unfold higmanExponent
  push_cast
  linarith only [h]

/-- An actual chart with a nonempty unit tail has a scalar Jacobi key at a positive rank. -/
theorem exists_actionRank (S : SimsUnitTailShape P) (hl : 0 < l) :
    ∃ a ∈ Finset.Icc 1 (min (P.layout.layerSize 1) (P.layout.layerSize 2)), W.HasScalarJacobiRank a :=
  W.exists_hasScalarJacobiRank S.binaryFirst S.binarySecond
    (S.all_binary (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)) (S.layerSize_eq_one (le_refl 3) (by omega))

/-- The class fibre at each positive action rank has the same reserved margin. -/
theorem gWith_jacobiRank_le (S : SimsUnitTailShape P) {a z : ℕ}
    (hzr : z = P.layout.layerSize 2 + l) (hz : 1024 ≤ z) (hdlo : 19 * z ≤ 10 * d)
    (hdhi : 10 * d ≤ 21 * z) (hl : 2 ≤ l) (hs : 2 * P.coreSize ≤ z + 8)
    (ha : 1 ≤ a) (har : a ≤ P.layout.layerSize 2) :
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
  have hgroups := gWith_simsJacobiRankOuterProfile_le V a S.binarySecond (S.layerSize_eq_one (le_refl 3) (by omega))
  have hcast := (Nat.cast_le (α := ℝ)).mpr hgroups
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hcast
  exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_sub_iff_add_le.mpr (S.exponent_add_margin_le V hzr hz hdlo hdhi hl hs ha har)))

end SimsUnitTailShape

/-- The full metadata count and three index choices (generating rank, tail
length and action rank) fit the window's reserved third of a square. -/
theorem card_simsUnitTailProfiles_mul_choices_le {m d l z : ℕ} (hm : m = d + z)
    (hz : 1024 ≤ z) (hd : 10 * d ≤ 21 * z) (hl : 2 ≤ l) (hlz : l ≤ z) :
    (m + 1) ^ 3 * Nat.card (SimsOuterProfile m d (l + 2)) ≤ 2 ^ (z ^ 2 / 3) := by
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
  have hprof := card_simsOuterProfile_le (d := d) (by omega : 0 < m) (by omega : 3 ≤ l + 2)
  have hj : 32 * j ≤ z := by dsimp [j]; omega
  have hbits : j * 3 + (m - 1 + (m + (l + 2) + (j + (j * (5 * z) + m)))) ≤ z ^ 2 / 3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have hm4 : m ≤ 4 * z := by omega
    have hsub := Nat.sub_le m 1
    have hsq := Nat.mul_le_mul_right z hj
    have hbase := Nat.mul_le_mul_right z hz
    nlinarith only [hj, hm4, hsub, hsq, hbase, hlz, hz]
  calc
    _ ≤ (2 ^ j) ^ 3 * (2 ^ (m - 1) * (2 ^ (m + (l + 2)) * (2 ^ j * (2 ^ (j * (5 * z)) * 2 ^ m)))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm' _) (hprof.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd' (Nat.mul_le_mul_right _ hsites)))))
    _ = 2 ^ (j * 3 + (m - 1 + (m + (l + 2) + (j + (j * (5 * z) + m))))) := by
      rw [← pow_mul]
      simp only [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsUnitTailShape.gWith_jacobiRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsUnitTailShape.gWith_jacobiRank_le

/--
info: 'Erdos1160.Higman.card_simsUnitTailProfiles_mul_choices_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsUnitTailProfiles_mul_choices_le
