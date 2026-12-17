module

public import Erdos1160.HigmanSimsJacobiRankProfile
public import Erdos1160.HigmanSimsShallowJacobiBudget
import Erdos1160.HigmanSimsPositiveExcessCost
import Erdos1160.HigmanSimsBreadthFeasibility
import Mathlib.Tactic.Linarith

/-!
# The scalar Jacobi group count on three binary higher layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {k : ℕ} {P : SimsOuterProfile (3 * k) (2 * k) 5}

/-- The shallow profile has binary first and second layers and unit heights
at weights three, four and five. -/
structure SimsShallowJacobiShape (P : SimsOuterProfile (3 * k) (2 * k) 5) : Prop where
  second : P.layout.layerSize 2 = k - 3
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  three : P.height 3 = 1
  four : P.height 4 = 1
  five : P.height 5 = 1

namespace SimsShallowJacobiShape

private theorem size_one {i : ℕ} (hh : P.height i = 1) : P.layout.layerSize i = 1 := by
  have hs : P.layout.layerSize i ≤ P.height i := calc
    _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)
  by_contra! hn
  have hz : P.layout.layerSize i = 0 := by omega
  let : IsEmpty (Fin (P.layout.layerSize i)) := ⟨fun j => by have := j.isLt; omega⟩
  have : P.height i = 0 := Finset.sum_of_isEmpty _
  omega

private theorem binary_of_height {i : ℕ} (hi : P.height i = 1) (j : Fin (P.layout.layerSize i)) :
    P.radixExponent i j = 1 := by
  have hlo := P.1.one_le_blocksFun (P.layout.locate i j)
  change 1 ≤ P.radixExponent i j at hlo
  have hhi : P.radixExponent i j ≤ P.height i :=
    Finset.single_le_sum (f := P.radixExponent i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private theorem six : P.height 6 = 0 := by
  let : IsEmpty (Fin (P.layout.layerSize 6)) := ⟨fun j => by
    have h := P.2.1.val.property (P.layout.locate 6 j)
    rw [P.layout.locate_weight] at h
    omega⟩
  exact Finset.sum_of_isEmpty _

/-- The full power array contributes no same-layer digits on this shape. -/
theorem power (S : SimsShallowJacobiShape P) (hk : 3 ≤ k) :
    simsPowerArrayExponent P.layout P.radixExponent 5 = (2 * k) * k + 3 * (k - 3) + 3 := by
  classical
  have hfirst := P.2.1.property
  have hsecond : P.height 2 = k - 3 := by
    change ∑ j, P.radixExponent 2 j = k - 3
    simp [S.binarySecond, S.second]
  have he : ∀ i ∈ Finset.Icc 1 5, ∀ j, P.radixExponent i j = 1 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    interval_cases i
    · exact S.binaryFirst
    · exact S.binarySecond
    · exact binary_of_height S.three
    · exact binary_of_height S.four
    · exact binary_of_height S.five
  unfold simsPowerArrayExponent
  calc
    _ = ∑ i ∈ Finset.Icc 1 5, P.layout.layerSize i * ∑ j ∈ Finset.Ioc i 5, P.height j := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [he i hi, SimsOuterProfile.height, simsRadixProfileHeight, SimsOuterProfile.radixExponent]
    _ = _ := by
      rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
      simp [show Finset.Ioc 1 5 = {2, 3, 4, 5} by decide,
        show Finset.Ioc 2 5 = {3, 4, 5} by decide, show Finset.Ioc 3 5 = {4, 5} by decide,
        show Finset.Ioc 4 5 = {5} by decide, hfirst, S.second, size_one S.three, size_one S.four,
        hsecond, S.three, S.four, S.five]
      rw [show k - 3 + (1 + (1 + 1)) = k by omega]
      omega

/-- The leading rows above weight two cost two rows per core generator. -/
theorem higherLeading (S : SimsShallowJacobiShape P) :
    P.sites.higherLeadingCost P.radixExponent = 2 * P.coreSize := by
  unfold SimsCurrentSites.higherLeadingCost
  change (∑ p : SimsCurrentSites.Higher P.layout, (fun j => P.height (j + 1) * P.coreSize) (P.layout.weight p.val)) = _
  rw [SimsCurrentSites.sum_higher_by_weight 5 P.2.1.val.property (fun j => P.height (j + 1) * P.coreSize),
    show Finset.Icc 3 5 = {3, 4, 5} by decide]
  norm_num [S.four, S.five, six (P := P), size_one S.three, size_one S.four]
  omega

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

omit [Group.IsNilpotent G] in
private theorem actual_height (i : ℕ) : (∑ t, W.chart.actual.radixExponent i t) = P.height i := by
  rw [W.radix]
  rfl

private theorem unit_breadth {i : ℕ} (hi : 0 < i) (hh : P.height (i + 1) = 1) :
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
  rw [actual_height W, hh] at hlo hhi
  by_contra! hn
  have hz : P.sites.breadth W.chart.actual i = 0 := by omega
  simp [hz] at hlo

/-- The remaining mixed digits occur at two positive excesses. The two
outside-pair credits have value one at weights three and four. -/
theorem excess (S : SimsShallowJacobiShape P) :
    (∑ j ∈ Finset.range (5 - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) +
      2 * (2 * k - P.coreSize).choose 2 =
      3 * ((2 * k).choose 2 - (k - 3)) + 2 * Nat.card P.sites.Mixed + P.coreSize := by
  classical
  have hb₃ := unit_breadth W (by decide : 0 < 3) S.four
  have hb₄ := unit_breadth W (by decide : 0 < 4) S.five
  have hb₅ := P.sites.breadth_eq_zero_of_successor W.chart.actual (by decide : 0 < 5)
    ((actual_height W 6).trans (six (P := P)))
  have hj (ξ : ℕ) := P.sites.positiveExcessCost_add_credit_of_lastWeight
    W.chart.actual 5 P.2.1.val.property ξ
  have e₁ := hj 1
  have e₂ := hj 2
  have e₃ := hj 3
  change (∑ j ∈ Finset.range 3, _) + _ = _
  rw [show Finset.range 3 = {0, 1, 2} by decide]
  simp only [Finset.sum_insert (by decide : 0 ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  dsimp only at e₁ e₂ e₃
  simp only [show Finset.Ico 2 (5 - 1) = {2, 3} by decide,
    show Finset.Ico 2 (5 - 2) = {2} by decide, show Finset.Ico 2 (5 - 3) = ∅ by decide,
    Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    Finset.sum_empty, ite_true, ite_eq_right (by decide : (3 : ℕ) ≠ 2),
    actual_height W, P.2.1.property, S.second, S.three, S.four, S.five, size_one S.three,
    hb₃, hb₄, hb₅, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at e₁ e₂ e₃
  rw [P.sites.card_mixed, size_one S.three]
  simp only [SimsOuterProfile.coreSize, Nat.reduceAdd]
  omega

private theorem jacobi_triples_le {d a : ℕ} (ha : a ≤ d) :
    d.choose 3 ≤ (d - a).choose 3 + a * d.choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := ih (by omega)
    have he : d - a = (d - (a + 1)) + 1 := by omega
    have hsplit : (d - a).choose 3 = (d - (a + 1)).choose 2 + (d - (a + 1)).choose 3 :=
      (congrArg (fun t : ℕ => t.choose 3) he).trans (Nat.choose_succ_succ' _ 2)
    calc
      _ ≤ _ := h
      _ = ((d - (a + 1)).choose 2 + (d - (a + 1)).choose 3) + a * d.choose 2 :=
        congrArg (fun t => t + a * d.choose 2) hsplit
      _ ≤ _ := by
        rw [Nat.succ_mul]
        have hm := Nat.choose_le_choose 2 (Nat.sub_le d (a + 1))
        omega

private theorem firstTable_add_triples_le {d r a : ℕ} (ha : a ≤ r) (had : a ≤ d) (hr : r ≤ d.choose 2) :
    simsJacobiFirstTableExponent d r a + d.choose 3 ≤
      a * (d + r) + r * (d.choose 2 - r) + a * r + (d - a).choose 3 := by
  have h := jacobi_triples_le had
  have he : a * (d.choose 2 - r) + a * r = a * d.choose 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  have hm := Nat.mul_le_mul_right (d.choose 2 - r) ha
  have hsub := Nat.choose_le_choose 3 (Nat.sub_le d a)
  unfold simsJacobiFirstTableExponent
  omega

/-- The exact natural exponent from the group count is bounded by the real
shallow exponent with the actual number of nondefining mixed sites. -/
theorem exponent_le (S : SimsShallowJacobiShape P) {a : ℕ} (hk : 3 ≤ k) (ha : a ≤ k - 3) :
    ((simsPowerArrayExponent P.layout P.radixExponent 5 + W.jacobiBracketExponent a : ℕ) : ℝ) ≤
      shallowJacobiExponent k P.coreSize (Nat.card P.sites.Mixed) a := by
  have hd : k - 3 ≤ (2 * k).choose 2 := by
    have he : 2 * k = (2 * k - 1) + 1 := by omega
    have hb : (2 * k).choose 2 = (2 * k - 1) + (2 * k - 1).choose 2 := by
      conv_lhs => rw [he, Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  have ht := firstTable_add_triples_le ha (by omega : a ≤ 2 * k) hd
  have hx := S.excess W
  have hc : (simsPowerArrayExponent P.layout P.radixExponent 5 + W.jacobiBracketExponent a) +
      (2 * (2 * k - P.coreSize).choose 2 + (2 * k).choose 3) ≤
      ((2 * k).choose 2 - (k - 3)) * k + (2 * k) * k + 3 * (k - 3) + 3 +
      2 * Nat.card P.sites.Mixed + 3 * P.coreSize +
      a * (2 * k + (k - 3)) + a * (k - 3) + (2 * k - a).choose 3 := by
    rw [S.power hk, SimsOuterProfile.Witness.jacobiBracketExponent, S.higherLeading,
      P.2.1.property]
    rw [congrArg (fun t => simsJacobiFirstTableExponent (2 * k) t a) S.second]
    have he : (k - 3) * ((2 * k).choose 2 - (k - 3)) +
        3 * ((2 * k).choose 2 - (k - 3)) = ((2 * k).choose 2 - (k - 3)) * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk, Nat.mul_comm]
    omega
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd] at hc'
  dsimp only [shallowJacobiExponent, shallowJacobiCharge]
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hc']

/-- One fixed-rank family of groups fits the Higman bound net of both outer
metadata and the allowance for choosing the scalar rank. -/
theorem gWith_jacobiRank_le (S : SimsShallowJacobiShape P) {a : ℕ} (hk : 512 ≤ k) (ha : a ≤ k - 3)
    (hcase : (2 ≤ a ∧ P.coreSize ≤ (k - 3) + 1) ∨ (a = 1 ∧ 3 * P.coreSize ≤ 2 * k)) :
    (gWith (fun H => ∃ V : P.Witness H, V.HasScalarJacobiRank a) (2 ^ (3 * k)) : ℝ) ≤
      2 ^ (higmanExponent (3 * k + 1) - 3 * k - shallowJacobiOuterBits k -
        Nat.clog 2 (k - 3 + 1)) := by
  classical
  let T := {H : FiniteGrp.{0} | Nat.card H = 2 ^ (3 * k) ∧
    ∃ V : P.Witness H, V.HasScalarJacobiRank a}
  by_cases hT : T.Nonempty
  case neg =>
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    unfold gWith
    change ((Quotient.mk _ '' T).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨R, hR, W, _⟩ := hT
  let : Group.IsNilpotent R := (IsPGroup.of_card hR).isNilpotent
  have hF : Nat.card P.sites.Mixed ≤ P.coreSize * (k - 3) := by
    rw [P.sites.card_mixed]
    refine (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin, S.second, Nat.mul_comm]
  have hbudget := shallowJacobiExponent_add_outer_and_rank_le hk hF ha hcase
  have hnum := S.exponent_le W (by omega : 3 ≤ k) ha
  have hgroups := gWith_simsJacobiRankOuterProfile_le W a S.binarySecond (size_one S.three)
  have hcast := (Nat.cast_le (α := ℝ)).mpr hgroups
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hcast
  apply hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith only [hnum, hbudget]

end SimsShallowJacobiShape

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsShallowJacobiShape.gWith_jacobiRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsShallowJacobiShape.gWith_jacobiRank_le
