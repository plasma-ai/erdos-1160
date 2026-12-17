module

public import Erdos1160.HigmanSimsDoubleFourth
import all Erdos1160.HigmanSimsDoubleFourth
import all Erdos1160.HigmanSimsUnitTailJacobi
import all Erdos1160.HigmanSimsDecomposableHeightBudget
import Erdos1160.HigmanSimsBreadthFeasibility
import Erdos1160.HigmanSimsPositiveExcessCost
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Consecutive higher layers of unit height with a doubled fourth layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d l : ℕ} {P : SimsOuterProfile m d (l + 2)}

/-- The fourth layer has height two and every other higher layer has height one. -/
structure SimsLongDoubleFourthShape (P : SimsOuterProfile m d (l + 2)) : Prop where
  length : 2 ≤ l
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  tail : ∀ i ∈ Finset.Icc 3 (l + 2), P.height i = 1 + if i = 4 then 1 else 0

namespace SimsLongDoubleFourthShape

private theorem three (S : SimsLongDoubleFourthShape P) : P.height 3 = 1 := by
  have hl := S.length
  simpa using S.tail 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

private theorem four (S : SimsLongDoubleFourthShape P) : P.height 4 = 2 := by
  have hl := S.length
  simpa using S.tail 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)

private theorem binary_three (S : SimsLongDoubleFourthShape P) (j : Fin (P.layout.layerSize 3)) :
    P.radixExponent 3 j = 1 := by
  have hlo : 1 ≤ P.radixExponent 3 j := P.1.one_le_blocksFun _
  have hhi : P.radixExponent 3 j ≤ P.height 3 := Finset.single_le_sum (f := P.radixExponent 3)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have := S.three
  omega

private theorem size_three (S : SimsLongDoubleFourthShape P) : P.layout.layerSize 3 = 1 := by
  have h : P.layout.layerSize 3 ≤ P.height 3 := calc
    _ = ∑ _j : Fin (P.layout.layerSize 3), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate 3 j)
  rw [S.three] at h
  by_contra! hn
  let : IsEmpty (Fin (P.layout.layerSize 3)) := ⟨fun j => by have := j.isLt; omega⟩
  have hz : P.height 3 = 0 := Finset.sum_of_isEmpty _
  have := S.three
  omega

private theorem sum_heavier (S : SimsLongDoubleFourthShape P) {i : ℕ} (hi : 2 ≤ i) :
    (∑ j ∈ Finset.Ioc i (l + 2), P.height j) = l + 2 - i + if i < 4 then 1 else 0 := by
  have hl := S.length
  have he := Finset.sum_congr (s₁ := Finset.Ioc i (l + 2)) rfl (fun j hj =>
    S.tail j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hj).1; omega, (Finset.mem_Ioc.mp hj).2⟩))
  simpa [Finset.sum_add_distrib, show 4 ≤ l + 2 by omega] using he

private theorem total_height (S : SimsLongDoubleFourthShape P) :
    (∑ j ∈ Finset.Icc 3 (l + 2), P.height j) = l + 1 := by
  have he := S.sum_heavier (i := 2) le_rfl
  simpa [← Finset.Icc_add_one_left_eq_Ioc] using he

private theorem orderExponent_eq (S : SimsLongDoubleFourthShape P) : m = d + P.layout.layerSize 2 + (l + 1) := by
  have h := sum_simsRadixProfileHeight P.1 P.2.1
  change (∑ i ∈ Finset.Icc 1 (l + 2), P.height i) = m at h
  have hb (i) (hi : ∀ j, P.radixExponent i j = 1) : P.height i = P.layout.layerSize i := by
    change (∑ j, P.radixExponent i j) = _
    simp [hi]
  rw [SimsUnitTailShape.sum_Icc_succ _ 1 (by omega), SimsUnitTailShape.sum_Icc_succ _ 2 (by omega),
    hb 1 S.binaryFirst, hb 2 S.binarySecond, P.2.1.property] at h
  change d + (P.layout.layerSize 2 + ∑ j ∈ Finset.Icc 3 (l + 2), P.height j) = m at h
  rw [S.total_height] at h
  omega

private theorem pairs_le (S : SimsLongDoubleFourthShape P) :
    (∑ i ∈ Finset.Icc 3 (l + 2), P.layout.layerSize i * ∑ j ∈ Finset.Ioc i (l + 2), P.height j) ≤
      (l + 1).choose 2 := by
  have hl := S.length
  let I := Finset.Icc 3 (l + 2)
  have base : (∑ i ∈ I, (l + 2 - i)) = l.choose 2 := by
    rw [show I = Finset.Icc 3 (l + 2) from rfl, SimsUnitTailShape.sum_Icc_tail, ← SimsUnitTailShape.tail_triangle]
    exact Finset.sum_congr rfl fun j _ => by omega
  have hmark (i) : P.layout.layerSize i ≤ P.height i := calc
    _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)
  calc
    _ ≤ ∑ i ∈ I, ((l + 2 - i) + (if i = 3 then 1 else 0) + (if i = 4 then l - 2 else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlo := (Finset.mem_Icc.mp hi).1
      have h := hmark i
      rw [S.tail i hi] at h
      rw [S.sum_heavier (by omega)]
      by_cases h3 : i = 3
      · subst i; simp at h ⊢; nlinarith only [Nat.mul_le_mul_right (l + 2 - 3 + 1) h]
      by_cases h4 : i = 4
      · subst i; simp at h ⊢; have := Nat.mul_le_mul_right (l - 2) h; omega
      · simp [h3, h4, show ¬ i < 4 by omega] at h ⊢
        exact (Nat.mul_le_mul_right _ h).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, base, Nat.choose_succ_succ, Nat.choose_one_right]
      simp [I, show 3 ≤ l + 2 by omega, show 4 ≤ l + 2 by omega]
      omega

private theorem same_zero (S : SimsLongDoubleFourthShape P) {i : ℕ} (hi : i ∈ Finset.Icc 1 (l + 2))
    (j : Fin (P.layout.layerSize i)) : (P.layout.layerSize i - 1 - j.val) * (P.radixExponent i j - 1) = 0 := by
  have hilo := (Finset.mem_Icc.mp hi).1
  rcases eq_or_lt_of_le hilo with rfl | hilo
  · simp [S.binaryFirst]
  rcases eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | hilo
  · simp [S.binarySecond]
  have h := S.tail i (Finset.mem_Icc.mpr ⟨hilo, (Finset.mem_Icc.mp hi).2⟩)
  have hbound : P.height i ≤ 2 := by split at h <;> omega
  by_cases hs : P.layout.layerSize i ≤ 1
  · rw [show P.layout.layerSize i - 1 = 0 by omega]; simp
  · have he := Finset.sum_tsub_distrib Finset.univ (fun q _ =>
        (show 1 ≤ P.radixExponent i q from P.1.one_le_blocksFun _))
    change (∑ q, (P.radixExponent i q - 1)) = P.height i - (∑ _q : Fin (P.layout.layerSize i), 1) at he
    have hle := Finset.single_le_sum (f := fun q => P.radixExponent i q - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [he] at hle
    rw [show (∑ _q : Fin (P.layout.layerSize i), (1 : ℕ)) = P.layout.layerSize i by simp] at hle
    rw [show P.radixExponent i j - 1 = 0 by omega, Nat.mul_zero]

theorem power_le (S : SimsLongDoubleFourthShape P) :
    simsPowerArrayExponent P.layout P.radixExponent (l + 2) ≤
      d * (P.layout.layerSize 2 + (l + 1)) + P.layout.layerSize 2 * (l + 1) + (l + 1).choose 2 := by
  let f (i : ℕ) := P.layout.layerSize i * ∑ j ∈ Finset.Ioc i (l + 2), P.height j
  have hp : simsPowerArrayExponent P.layout P.radixExponent (l + 2) = ∑ i ∈ Finset.Icc 1 (l + 2), f i := by
    unfold simsPowerArrayExponent
    apply Finset.sum_congr rfl
    intro i hi
    simp only [S.same_zero hi, Finset.sum_const_zero, Nat.add_zero]
    rfl
  have h₂ : P.height 2 = P.layout.layerSize 2 := by
    change (∑ j, P.radixExponent 2 j) = _
    simp [S.binarySecond]
  have h₁ : f 1 = d * (P.layout.layerSize 2 + (l + 1)) := by
    unfold f
    rw [P.2.1.property, show Finset.Ioc 1 (l + 2) = insert 2 (Finset.Ioc 2 (l + 2)) by
      ext j; simp; omega, Finset.sum_insert (by simp), h₂, S.sum_heavier (by decide)]
    simp
  have h₂' : f 2 = P.layout.layerSize 2 * (l + 1) := by simp [f, S.sum_heavier (le_refl 2)]
  rw [hp, SimsUnitTailShape.sum_Icc_succ _ 1 (by omega), SimsUnitTailShape.sum_Icc_succ _ 2 (by omega),
    h₁, h₂']
  change _ + (_ + ∑ i ∈ Finset.Icc 3 (l + 2), P.layout.layerSize i * ∑ j ∈ Finset.Ioc i (l + 2), P.height j) ≤ _
  have := S.pairs_le
  omega

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

private theorem breadth_pos (S : SimsLongDoubleFourthShape P) {j : ℕ} (hj : j + 1 < l) :
    1 ≤ P.sites.breadth W.chart.actual (2 + (j + 1)) := by
  let U : SimsCurrentWitness P.sites W.chart 1 :=
    { carrier := G
      chart := W.chart
      prior := ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
      boundedPower := W.boundedPower
      bounded := fun p q _ => W.boundedBracket p q
      second := W.second
      third := W.third }
  have he := U.successorHeight_le (by omega : 0 < 2 + (j + 1))
  rw [SimsUnitTailShape.actualHeight W] at he
  have ht := S.tail (2 + (j + 1) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  by_contra! h
  have hzero : P.sites.breadth W.chart.actual (2 + (j + 1)) = 0 := by omega
  simp only [hzero, Nat.mul_zero] at he
  omega

/-- Every nonterminal occupied higher layer supplies one outside-pair credit.
The initial scalar action already encodes the third-layer mixed entries. -/
theorem bracket_add_credit_le (S : SimsLongDoubleFourthShape P) (a : ℕ) :
    W.jacobiBracketExponent a + (l - 1) * (d - P.coreSize).choose 2 ≤
      simsJacobiFirstTableExponent d (P.layout.layerSize 2) a +
        (l + 1) * (d.choose 2 - P.layout.layerSize 2) + l * Nat.card P.sites.Mixed +
        (l + 1).choose 2 * P.coreSize := by
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let w := fun p : SimsCurrentSites.Higher P.layout => P.layout.weight p.val
  let Q := (d - s).choose 2
  let J := Finset.range l
  have hfirst : (∑ j ∈ J, P.height (2 + (j + 1))) ≤ l + 1 := by
    simpa only [show ∀ j : ℕ, 2 + (j + 1) = 3 + j by omega] using (shifted_height_le P 3 l).trans_eq S.total_height
  have hmixed : (∑ j ∈ J, P.height (3 + (j + 1))) ≤ l := by
    have h := (height_add_shifted_le P 3 l).trans_eq S.total_height
    rw [S.three] at h
    change _ + (∑ j ∈ J, _) ≤ _ at h
    omega
  have hh :
      P.sites.higherLeadingCost P.radixExponent +
        (∑ j ∈ J, ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) ≤
        (l + 1).choose 2 * s := by
    change (∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s) + _ ≤ _
    rw [Finset.sum_comm (s := J), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ p : SimsCurrentSites.Higher P.layout, (∑ t ∈ Finset.Ioc (w p) (l + 2), P.height t) * s := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.sum_mul, ← Nat.add_mul]
        apply Nat.mul_le_mul_right
        simpa only [Finset.Icc_add_one_left_eq_Ioc] using height_add_shifted_le P (w p + 1) l
      _ = (∑ i ∈ Finset.Icc 3 (l + 2), P.layout.layerSize i * ∑ t ∈ Finset.Ioc i (l + 2), P.height t) * s := by
        rw [Finset.sum_mul]
        rw [SimsCurrentSites.sum_higher_by_weight (l + 2) P.2.1.val.property
          (fun i => (∑ t ∈ Finset.Ioc i (l + 2), P.height t) * s)]
        simp only [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ S.pairs_le
  have hx (j : ℕ) : P.sites.positiveExcessCost W.chart.actual (j + 1) +
      (if j + 1 < l then Q else 0) ≤
      P.height (2 + (j + 1)) * (d.choose 2 - r) + (P.height (3 + (j + 1)) * Nat.card P.sites.Mixed +
        ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) := by
    have he := P.sites.positiveExcessCost_add_credit W.chart.actual (j + 1)
    dsimp only at he
    rw [W.radix, P.2.1.property, ← P.sites.card_mixed] at he
    apply (Nat.add_le_add_left _ _).trans_eq he
    by_cases hj : j + 1 < l
    · rw [ite_eq_left hj]
      exact (Nat.one_mul Q).symm.le.trans (Nat.mul_le_mul_right _ (S.breadth_pos W hj))
    · simp [hj]
  have hxsum := Finset.sum_le_sum (s := Finset.range l) (fun j _ => hx j)
  simp only [Finset.sum_add_distrib, SimsUnitTailShape.sum_before_last] at hxsum
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hxsum
  have hA := Nat.mul_le_mul_right (d.choose 2 - r) hfirst
  have hF := Nat.mul_le_mul_right (Nat.card P.sites.Mixed) hmixed
  unfold SimsOuterProfile.Witness.jacobiBracketExponent
  rw [P.2.1.property, show l + 2 - 2 = l by omega]
  dsimp only [J, r, s, Q] at *
  omega

/-- The obstruction to scalar rank one applies at every cutoff in this family. -/
theorem exists_actionRank (S : SimsLongDoubleFourthShape P) :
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

/-- At every length the second scalar rank covers the missing outside credit.
A virtual core of at least eight gives uniform comparison for the smallest cores. -/
theorem exponent_add_margin_le (S : SimsLongDoubleFourthShape P) {a z : ℕ}
    (hm : m = d + z) (hz : 1024 ≤ z) (hlo : 19 * z ≤ 10 * d) (hhi : 10 * d ≤ 21 * z)
    (hs : 2 * P.coreSize ≤ z + 8) (ha : 2 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    ((simsPowerArrayExponent P.layout P.radixExponent (l + 2) + W.jacobiBracketExponent a : ℕ) : ℝ) +
      (z : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m := by
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let v := max s 8
  let L := l + 1
  let E := simsPowerArrayExponent P.layout P.radixExponent (l + 2) + W.jacobiBracketExponent a
  have hl := S.length
  have horder := S.orderExponent_eq
  have hzr : z = r + L := by dsimp [r, L]; omega
  have hrd : r ≤ d := by omega
  have hv : 2 * v ≤ z + 8 := by dsimp [v, s]; omega
  have hvd : v ≤ d := by omega
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hlo' : 19 * (z : ℝ) ≤ 10 * d := by exact_mod_cast hlo
  have hhi' : 10 * (d : ℝ) ≤ 21 * z := by exact_mod_cast hhi
  have hrz' : (r : ℝ) ≤ z := by exact_mod_cast (show r ≤ z by omega)
  have hgap : d + 2 * r ≤ (d - r).choose 2 := by
    have hmul : (9 * (z : ℝ) / 10) * (9 * z / 10 - 1) ≤
        (d - (r : ℝ)) * (d - r - 1) := by apply mul_le_mul <;> linarith
    have h : (d : ℝ) + 2 * r ≤ ((d - r).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub hrd]
      nlinarith only [hmul, hhi', hrz', hz', mul_nonneg (sub_nonneg.mpr hz') (show (0 : ℝ) ≤ z by positivity)]
    exact_mod_cast h
  have hrD : r ≤ d.choose 2 := by
    have h := Nat.choose_le_choose 2 (Nat.sub_le d r)
    omega
  have ht := SimsDoubleFourthShape.firstTable_le_two_charge (r := r) ha har hrd hrD hgap
  have hsecond : (d - v).choose 2 + (d + 2 * r) ≤ (d - 2).choose 2 := by
    have h := Nat.choose_le_choose 2 (show d - v ≤ d - 8 by dsimp [v]; omega)
    have hbound : (((d - 8).choose 2 : ℕ) : ℝ) + (d + 2 * r) ≤ ((d - 2).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (by omega : 8 ≤ d), Nat.cast_sub (by omega : 2 ≤ d)]
      have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd
      push_cast
      nlinarith only [hrd', hlo', hz']
    exact (Nat.add_le_add_right h _).trans (by exact_mod_cast hbound)
  have hvS : s ≤ v := le_max_left _ _
  have hcredit : (L - 1) * (d - v).choose 2 ≤ (l - 1) * (d - s).choose 2 + (d - v).choose 2 := by
    rw [show L - 1 = (l - 1) + 1 by dsimp [L]; omega, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (by omega))) _
  have hF : Nat.card P.sites.Mixed ≤ v * r := by
    rw [P.sites.card_mixed]
    refine (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hvS
  have hcap : E + (L - 1) * (d - v).choose 2 + (d - 1).choose 2 ≤
      z * (d.choose 2 - r) + d * z + r * L + L.choose 2 + d + 2 * r +
      (L - 1) * (v * r) + L.choose 2 * v := by
    have hp := S.power_le
    have hb := S.bracket_add_credit_le W a
    change simsPowerArrayExponent P.layout P.radixExponent (l + 2) ≤ d * (r + L) + r * L + L.choose 2 at hp
    change W.jacobiBracketExponent a + (l - 1) * (d - s).choose 2 ≤
      simsJacobiFirstTableExponent d r a + L * (d.choose 2 - r) + l * Nat.card P.sites.Mixed +
      L.choose 2 * s at hb
    have hF' := Nat.mul_le_mul_left l hF
    have hHS := Nat.mul_le_mul_left (L.choose 2) hvS
    rw [← hzr] at hp
    rw [show z * (d.choose 2 - r) = r * (d.choose 2 - r) + L * (d.choose 2 - r) by rw [hzr, Nat.add_mul]]
    rw [show L - 1 = l by simp [L]] at hcredit ⊢
    dsimp only [E]
    omega
  have hE := (Nat.cast_le (α := ℝ)).mpr hcap
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrD, Nat.cast_sub hvd,
    Nat.cast_sub (by dsimp [L]; omega : 1 ≤ L), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_choose_two] at hE
  have h := SimsUnitTailShape.real_window (l := (L : ℝ)) (s := (v : ℝ)) (r := (r : ℝ)) (d := (d : ℝ))
    (z := (z : ℝ)) hz' (by exact_mod_cast hzr) hlo' hhi' (by exact_mod_cast (show 2 ≤ L by dsimp [L]; omega))
    (by positivity : 0 ≤ (r : ℝ)) (by exact_mod_cast hv) (E := (E : ℝ)) (by convert hE using 1 <;> ring)
  change (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ _
  rw [hm]
  unfold higmanExponent
  push_cast
  linarith only [h]

/-- The class fibre at every action rank at least two has the same reserved margin. -/
theorem gWith_jacobiRank_le (S : SimsLongDoubleFourthShape P) {a z : ℕ}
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

end SimsLongDoubleFourthShape

/-- A small-core window chart with a doubled fourth layer and an arbitrary
number of subsequent unit layers. -/
def HasSimsSmallCoreLongDoubleFourth (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d l : ℕ) (P : SimsOuterProfile m d (l + 2)) (_W : P.Witness G), SimsLongDoubleFourthShape P ∧
    1024 ≤ m - d ∧ 19 * (m - d) ≤ 10 * d ∧ 10 * d ≤ 21 * (m - d) ∧ 2 * P.coreSize ≤ m - d + 8

theorem HasSimsSmallCoreDoubleFourth.longDoubleFourth {G : FiniteGrp.{0}} (h : HasSimsSmallCoreDoubleFourth m G) :
    HasSimsSmallCoreLongDoubleFourth m G := by
  obtain ⟨d, P, W, S, hwin⟩ := h
  refine ⟨d, 2, P, W, ⟨by decide, S.binaryFirst, S.binarySecond, ?_⟩, hwin⟩
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  interval_cases i <;> simp [S.three, S.four]

private def HasUnitOrDoubleFourthAtRank (m d l a : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : SimsOuterProfile m d (l + 2)) (W : P.Witness G),
    (SimsUnitTailShape P ∨ (SimsLongDoubleFourthShape P ∧ 2 ≤ a)) ∧
      2 * P.coreSize ≤ m - d + 8 ∧ a ≤ P.layout.layerSize 2 ∧ W.HasScalarJacobiRank a

variable {a : ℕ}

private theorem unitOrDoubleFourthTriple_le (hd : d ≤ m) (hz : 1024 ≤ m - d)
    (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d)) (hl : 2 ≤ l) (hlz : l ≤ m - d)
    (ha : 1 ≤ a) :
    (((m + 1) ^ 3 : ℕ) : ℝ) * gWith (HasUnitOrDoubleFourthAtRank m d l a) (2 ^ m) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let z := m - d
  let I := {P : SimsOuterProfile m d (l + 2) // (SimsUnitTailShape P ∨ (SimsLongDoubleFourthShape P ∧ 2 ≤ a)) ∧ 2 * P.coreSize ≤ z + 8 ∧
    a ≤ P.layout.layerSize 2}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : i.val.Witness G, W.HasScalarJacobiRank a
  let B := higmanExponent (m + 1) - m
  let C := (z : ℝ) ^ 2 / 3
  have hcount (i : I) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ (B - C) := by
    rcases i.property.1 with hU | ⟨hD, ha₂⟩
    · have he := hU.orderExponent_eq
      exact hU.gWith_jacobiRank_le (by dsimp [z]; omega) hz hlo hhi hl i.property.2.1 ha i.property.2.2
    · exact hD.gWith_jacobiRank_le (by dsimp [z]; omega) hz hlo hhi i.property.2.1 ha₂ i.property.2.2
  have hsum : gWith (HasUnitOrDoubleFourthAtRank m d l a) (2 ^ m) ≤ ∑ i, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨P, W, hP, hs, hr, hW⟩
    exact ⟨⟨P, hP, hs, hr⟩, W, hW⟩
  have hsum' : (gWith (HasUnitOrDoubleFourthAtRank m d l a) (2 ^ m) : ℝ) ≤ Nat.card I * 2 ^ (B - C) := calc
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

private abbrev UnitOrDoubleFourthTriple (m : ℕ) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

/-- Sum both kinds of higher profile in one Higman allowance. Each outer profile is
counted once at fixed generating rank, length and scalar rank. -/
theorem gWith_simsSmallCoreUnitTail_or_longDoubleFourth_le_higman (m : ℕ) :
    (gWith (fun G => HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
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
info: 'Erdos1160.Higman.gWith_simsSmallCoreUnitTail_or_longDoubleFourth_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsSmallCoreUnitTail_or_longDoubleFourth_le_higman
