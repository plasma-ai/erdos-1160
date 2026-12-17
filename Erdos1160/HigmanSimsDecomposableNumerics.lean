module

public import Erdos1160.HigmanSimsDecomposableUnion
import Mathlib.Data.Nat.Choose.Bounds
public import Erdos1160.Hypotheses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
meta import Lean.Elab.Tactic.Omega

/-!
# Quadratic budgets for decomposable profiles of small deeper height
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} (P : SimsOuterProfile m d c)

private theorem layerSize_le_height (i : ℕ) : P.layout.layerSize i ≤ P.height i := by
  calc
    _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)

private theorem height_eq_zero_of_lt {u : ℕ} (hu : c < u) : P.height u = 0 := by
  let : IsEmpty (Fin (P.layout.layerSize u)) := ⟨fun j => by
    have h := P.2.1.val.property (P.layout.locate u j)
    rw [P.layout.locate_weight] at h
    omega⟩
  change ∑ _j, _ = 0
  exact Finset.sum_of_isEmpty _

private theorem sum_shifted_height_le (t k : ℕ) (ht : 3 ≤ t) :
    (∑ j ∈ Finset.range k, P.height (t + j)) ≤ ∑ i ∈ Finset.Icc 3 c, P.height i := by
  classical
  let S := (Finset.range k).filter fun j => t + j ≤ c
  calc
    _ = ∑ j ∈ S, P.height (t + j) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      exact height_eq_zero_of_lt P (by simpa [S, hj] using hn)
    _ = ∑ u ∈ S.image (fun j => t + j), P.height u := by
      symm
      apply Finset.sum_image
      intro a ha b hb h
      exact Nat.add_left_cancel h
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hj).2⟩

private theorem sum_layerSize_eq :
    (∑ i ∈ Finset.Icc 1 c, P.layout.layerSize i) = P.size := by
  simpa using P.layout.sum_over_layers
    (fun p => Finset.mem_Icc.mpr ⟨P.layout.min_weight p, P.2.1.val.property p⟩)
    (fun _ => 1 : Fin P.size → ℕ)

private theorem first_second_size_le (hc : 2 ≤ c) : d + P.layout.layerSize 2 ≤ m := by
  have hsub : Finset.Icc 1 2 ⊆ Finset.Icc 1 c := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hc⟩
  have h := (Finset.sum_le_sum_of_subset hsub (f := P.layout.layerSize)).trans
    ((sum_layerSize_eq P).le.trans P.1.length_le)
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
  simpa [P.2.1.property] using h

/-- The power rows of every decoded radix profile cost at most one bit per
ordered pair of units of height. -/
theorem SimsOuterProfile.powerArrayExponent_le_sq :
    simsPowerArrayExponent P.layout P.radixExponent c ≤ m ^ 2 := by
  classical
  have hrow (i : ℕ) (hi : i ∈ Finset.Icc 1 c) :
      P.height i + (∑ j ∈ Finset.Ioc i c, P.height j) ≤ m := by
    have hsub : insert i (Finset.Ioc i c) ⊆ Finset.Icc 1 c := by
      intro j hj
      obtain rfl | hj := Finset.mem_insert.mp hj
      · exact hi
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans (Finset.mem_Ioc.mp hj).1.le,
          (Finset.mem_Ioc.mp hj).2⟩
    have h := (Finset.sum_le_sum_of_subset hsub (f := P.height)).trans_eq
      (sum_simsRadixProfileHeight P.1 P.2.1)
    simpa using h
  unfold simsPowerArrayExponent
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 c, P.layout.layerSize i * m := by
      apply Finset.sum_le_sum
      intro i hi
      have hsame : (∑ q : Fin (P.layout.layerSize i),
          (P.layout.layerSize i - 1 - q.val) * (P.radixExponent i q - 1)) ≤
          P.layout.layerSize i * P.height i := by
        change _ ≤ _ * ∑ q, P.radixExponent i q
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun q _ => Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      exact (Nat.add_le_add_left hsame _).trans (by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        rw [Nat.add_comm]
        exact hrow i hi)
    _ = P.size * m := by rw [← Finset.sum_mul, sum_layerSize_eq]
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_right m P.1.length_le

private theorem sum_decomposable_tail_le {G : Type*} [Group G] [Finite G] (W : P.Witness G)
    (hdeep : (∑ i ∈ Finset.Icc 3 c, P.height i) ≤ 3) :
    P.sites.leadingTailCost P.radixExponent +
        (∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) ≤
      3 * d.choose 2 + 6 * (P.layout.layerSize 2 * d) + 18 * d := by
  classical
  let F := (simsSelectedThirdPositions P.sites.b).card - P.layout.layerSize 3
  let w (p : SimsCurrentSites.Higher P.layout) := P.layout.weight p.val
  let s := P.coreSize
  let D := d.choose 2
  have hF : F ≤ P.layout.layerSize 2 * d := by
    refine (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ P.2.2.1.isLt)
  have hcount : Fintype.card (SimsCurrentSites.Higher P.layout) ≤ 3 := by
    have h := SimsCurrentSites.sum_higher_by_weight c P.2.1.val.property (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h.trans_le ((Finset.sum_le_sum fun i _ => layerSize_le_height P i).trans hdeep)
  have hshift (t k : ℕ) (ht : 3 ≤ t) :
      (∑ j ∈ Finset.range k, P.height (t + j)) ≤ 3 := (sum_shifted_height_le P t k ht).trans hdeep
  have hone (t : ℕ) (ht : 3 ≤ t) : P.height t ≤ 3 := by simpa using hshift t 1 ht
  have hhigher (f : SimsCurrentSites.Higher P.layout → ℕ) (hf : ∀ p, f p ≤ 3) :
      (∑ p, f p * s) ≤ 9 * d := by
    calc
      _ ≤ ∑ _p : SimsCurrentSites.Higher P.layout, 3 * s :=
        Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ (hf p)
      _ = Fintype.card (SimsCurrentSites.Higher P.layout) * (3 * s) := by simp
      _ ≤ 3 * (3 * d) := Nat.mul_le_mul hcount (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ P.2.2.1.isLt))
      _ = _ := by omega
  have hlead : P.sites.leadingTailCost P.radixExponent ≤ 3 * (P.layout.layerSize 2 * d) + 9 * d := by
    exact Nat.add_le_add (Nat.mul_le_mul (hone 3 le_rfl) hF)
      (hhigher (fun p => P.height (w p + 1)) fun p => hone _ (by have := p.property; dsimp [w]; omega))
  let J := Finset.range (c - 2)
  have hstep (j : ℕ) : P.sites.positiveExcessCost W.chart.actual (j + 1) ≤
      P.height (3 + j) * D +
        (P.height (4 + j) * F + ∑ p, P.height ((w p + 2) + j) * s) := by
    have h := P.sites.positiveExcessCost_add_credit W.chart.actual (j + 1)
    dsimp only at h
    rw [W.radix] at h
    have htwo : 2 + (j + 1) = 3 + j := by omega
    have hthree : 3 + (j + 1) = 4 + j := by omega
    have hnext (n : ℕ) : n + 1 + (j + 1) = n + 2 + j := by omega
    rw [htwo, hthree, P.2.1.property] at h
    refine (Nat.le_add_right _ _).trans (h.le.trans ?_)
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le D _))
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro p _
    change P.height (w p + 1 + (j + 1)) * s ≤ P.height (w p + 2 + j) * s
    rw [hnext]
  have hpos : (∑ j ∈ J, P.sites.positiveExcessCost W.chart.actual (j + 1)) ≤
      3 * D + (3 * (P.layout.layerSize 2 * d) + 9 * d) := by
    apply (Finset.sum_le_sum fun j _ => hstep j).trans
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_comm (s := J) (t := Finset.univ)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hshift 3 _ le_rfl))
      (Nat.add_le_add (Nat.mul_le_mul (hshift 4 _ (by decide)) hF)
        (by
          rw [Finset.sum_mul]
          apply hhigher
          intro p
          apply hshift
          have hp : 3 ≤ w p := p.property
          omega))
  dsimp only [J, D] at hpos
  omega

/-- A hyperplane of decomposable rows leaves at most one unrestricted output.
All remaining bracket costs are quadratic if the deeper layers have total
height at most three. -/
theorem SimsOuterProfile.Witness.decomposableBracketExponent_le_quad {G : Type*} [Group G] [Finite G]
    (W : P.Witness G) (hc : 2 ≤ c) (hdeep : (∑ i ∈ Finset.Icc 3 c, P.height i) ≤ 3) :
    W.decomposableBracketExponent (P.layout.layerSize 2 - 1) ≤ 4 * m ^ 2 + 18 * m := by
  let r := P.layout.layerSize 2
  have hdr : d + r ≤ m := first_second_size_le P hc
  have hgap : r - (r - 1) ≤ 1 := by omega
  have htail := sum_decomposable_tail_le P W hdeep
  have hmix : 2 * d * (r - 1) ≤ 2 * d * r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hfree : (r - (r - 1)) * d.choose 2 ≤ d ^ 2 :=
    (Nat.mul_le_mul hgap (Nat.choose_le_pow d 2)).trans_eq (one_mul _)
  have hD := Nat.choose_le_pow d 2
  unfold decomposableBracketExponent
  dsimp only
  rw [P.2.1.property]
  change r ^ 2 + 2 * d * (r - 1) + (r - (r - 1)) * d.choose 2 + _ ≤ _
  change _ ≤ 3 * d.choose 2 + 6 * (r * d) + 18 * d at htail
  have hpartial : r ^ 2 + 2 * d * (r - 1) + (r - (r - 1)) * d.choose 2 +
      (P.sites.leadingTailCost P.radixExponent +
        ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) ≤
      4 * (d + r) ^ 2 + 18 * d := by nlinarith
  exact hpartial.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdr 2))
    (Nat.mul_le_mul_left _ (by omega)))

/-- Include the choice of radix composition, layout, sites and breadths in
the estimate for a fixed generating rank and any cutoff at most the order
exponent. -/
theorem card_simsOuterProfile_le_quad_of_cutoff {m d c : ℕ} (hc : 3 ≤ c) (hcm : c ≤ m)
    (hd : d ≤ m) :
    Nat.card (SimsOuterProfile m d c) ≤ 2 ^ (2 * m ^ 2 + 5 * m) := by
  have hbase := Nat.lt_two_pow_self (n := m)
  have hsite : m ^ (d + 2 * (m - d)) ≤ 2 ^ (2 * m ^ 2) := by
    calc
      _ ≤ (2 ^ m) ^ (d + 2 * (m - d)) := Nat.pow_le_pow_left hbase.le _
      _ ≤ (2 ^ m) ^ (2 * m) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hcore : d + 1 ≤ 2 ^ m := by omega
  have hz : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hdepth : 2 ^ (m + c) ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by decide) (by omega)
  refine (card_simsOuterProfile_le (by omega) hc).trans ?_
  calc
    _ ≤ 2 ^ m * (2 ^ (m + m) * (2 ^ m * (2 ^ (2 * m ^ 2) * 2 ^ m))) :=
      Nat.mul_le_mul hz (Nat.mul_le_mul hdepth (Nat.mul_le_mul hcore (Nat.mul_le_mul_right _ hsite)))
    _ = _ := by simp only [← pow_add]; congr 1; omega

/-- The same metadata bound at the cutoff given by the order exponent. -/
theorem card_simsOuterProfile_le_quad {m d : ℕ} (hm : 3 ≤ m) (hd : d ≤ m) :
    Nat.card (SimsOuterProfile m d m) ≤ 2 ^ (2 * m ^ 2 + 5 * m) :=
  card_simsOuterProfile_le_quad_of_cutoff hm le_rfl hd

noncomputable local instance {m d : ℕ} : Fintype (SimsOuterProfile m d m) := Fintype.ofFinite _

/-- Uniform numerical budget for every rank and outer metadata profile.
Each term includes the power arrays and the uniform bracket bound. -/
theorem sum_simsDecomposableProfileBudgets_le {m : ℕ} (hm : 3 ≤ m) :
    (∑ d ∈ Finset.range (m + 1), ∑ _P : SimsOuterProfile m d m,
      2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m))) ≤ 2 ^ (7 * m ^ 2 + 24 * m) := by
  classical
  calc
    _ ≤ ∑ _d ∈ Finset.range (m + 1), 2 ^ (2 * m ^ 2 + 5 * m) * 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m)) := by
      apply Finset.sum_le_sum
      intro d hd
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (card_simsOuterProfile_le_quad hm (by simpa using Finset.mem_range.mp hd))
    _ = (m + 1) * (2 ^ (2 * m ^ 2 + 5 * m) * 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m))) := by simp
    _ ≤ 2 ^ m * (2 ^ (2 * m ^ 2 + 5 * m) * 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m))) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m))
    _ = _ := by simp only [← pow_add]; congr 1; omega

/-- The combined quadratic budget fits the effective Higman target from
order exponent 104 onward. -/
theorem simsDecomposableBudget_le_higman {m : ℕ} (hm : 104 ≤ m) :
    (2 : ℝ) ^ (7 * m ^ 2 + 24 * m : ℕ) ≤ 2 ^ (higmanExponent (m + 1) - m) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold higmanExponent
  push_cast
  have hm' : (104 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sq_nonneg (m : ℝ)),
    mul_nonneg (sub_nonneg.mpr hm') (by positivity : 0 ≤ (m : ℝ))]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.decomposableBracketExponent_le_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.decomposableBracketExponent_le_quad

/--
info: 'Erdos1160.Higman.simsDecomposableBudget_le_higman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos1160.Higman.simsDecomposableBudget_le_higman
