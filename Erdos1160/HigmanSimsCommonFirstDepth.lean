module

public import Erdos1160.HigmanSimsCommonFirstStoredPowerCount
public import Erdos1160.HigmanSimsTerminalTwoWindow
import all Erdos1160.HigmanSimsTerminalMixedWindow
import all Erdos1160.HigmanSimsDecomposableHeightBudget
import all Erdos1160.HigmanSimsDecomposableNumerics
import Erdos1160.HigmanSimsPositiveExcessCost
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Common-first charts with arbitrary higher layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The number of pairs with strictly increasing weights at least three,
counting each mark with its radix height. -/
def SimsOuterProfile.higherPairs (P : SimsOuterProfile m d c) : ℕ :=
  ∑ i ∈ Finset.Icc 3 c, P.height i * ∑ j ∈ Finset.Ioc i c, P.height j

/-- A profile in the middle-rank window whose continuation fits the two-row
Jacobi saving. The third-layer common-first factor is imposed on the witness. -/
structure SimsCommonFirstDepthWindow (P : SimsOuterProfile m d c) : Prop where
  cutoff : 3 ≤ c
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  thirdLower : 2 ≤ P.layout.layerSize 3
  heightBound : 1024 ≤ m - d
  lower : 19 * (m - d) ≤ 10 * d
  upper : 10 * d ≤ 21 * (m - d)
  continuation :
    let z := m - d
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    4 * ((P.coreSize + 1) * P.higherPairs + Nat.card P.sites.Mixed * (z - r - t)) ≤
      4 * ((t - 2) * d.choose 2 + r * (r - t)) + z ^ 2

private theorem split_heights {h : ℕ → ℕ} {i : ℕ} (hi : i ≤ c) :
    (∑ j ∈ Finset.Icc i c, h j) = h i + ∑ j ∈ Finset.Icc (i + 1) c, h j := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hi, Finset.sum_insert (by simp)]

namespace SimsOuterProfile.Witness

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

include W in
private theorem binary_all (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (i : ℕ) (hi : 1 ≤ i) (j : Fin (P.layout.layerSize i)) : P.radixExponent i j = 1 := by
  rcases i with _ | u
  · omega
  rcases u with _ | u
  · exact h₁ j
  rcases u with _ | u
  · exact h₂ j
  exact W.higher_radix_one_of_binaryFirst h₁ (by omega) j

private theorem height_eq_size {i : ℕ} (hi : ∀ j, P.radixExponent i j = 1) : P.height i = P.layout.layerSize i := by
  change (∑ j, P.radixExponent i j) = _
  simp [hi]

/-- The second layer uses at most the height above the generating rank. -/
theorem secondRank_le_orderComplement (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) : P.layout.layerSize 2 ≤ m-d := by
  have hsum : (∑ i ∈ Finset.Icc 1 c, P.height i) = m := sum_simsRadixProfileHeight P.1 P.2.1
  rw [split_heights (by omega : 1 ≤ c), split_heights (by omega : 2 ≤ c), height_eq_size h₁,
    height_eq_size h₂, P.2.1.property] at hsum
  omega

include W in
/-- Binary actual layers split the power array into the first row, the second
row, and the strict upper triangle of higher weights. -/
theorem commonFirst_power_eq (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    simsPowerArrayExponent P.layout P.radixExponent c =
      d * (m - d) + r * (m - d - r) + P.higherPairs := by
  intro r
  have he := W.binary_all h₁ h₂
  have hsum : (∑ i ∈ Finset.Icc 1 c, P.height i) = m := sum_simsRadixProfileHeight P.1 P.2.1
  rw [split_heights (by omega : 1 ≤ c), height_eq_size h₁, P.2.1.property] at hsum
  change d + (∑ i ∈ Finset.Icc 2 c, P.height i) = m at hsum
  have htwo : (∑ i ∈ Finset.Icc 2 c, P.height i) = m - d := by omega
  have hthree := P.sum_height_ge_three h₁ h₂
  have hcost : simsPowerArrayExponent P.layout P.radixExponent c =
      ∑ i ∈ Finset.Icc 1 c, P.height i * ∑ j ∈ Finset.Ioc i c, P.height j := by
    unfold simsPowerArrayExponent
    apply Finset.sum_congr rfl
    intro i hi
    have hb := he i (Finset.mem_Icc.mp hi).1
    change P.layout.layerSize i * (∑ j ∈ Finset.Ioc i c, P.height j) +
      (∑ q, (P.layout.layerSize i - 1 - q.val) * (P.radixExponent i q - 1)) = _
    simp [hb, height_eq_size hb]
  rw [hcost, split_heights (by omega : 1 ≤ c), split_heights (by omega : 2 ≤ c)]
  simp only [← Finset.Icc_add_one_left_eq_Ioc, htwo, hthree, height_eq_size h₁,
    height_eq_size h₂, P.2.1.property, Nat.reduceAdd]
  rw [Nat.add_assoc]
  congr 2
  unfold SimsOuterProfile.higherPairs
  simp only [Finset.Icc_add_one_left_eq_Ioc]

include W in
/-- Only heights strictly above three carry further mixed-site charges after
the common-first key has fixed every weight-three mixed coordinate. -/
theorem commonFirst_continuation_le (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let H := m - d - P.layout.layerSize 2
    P.sites.higherLeadingCost P.radixExponent +
      (∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) ≤
      H * (d.choose 2 - P.layout.layerSize 2) + Nat.card P.sites.Mixed * (H - P.layout.layerSize 3) +
        P.coreSize * P.higherPairs := by
  classical
  intro H
  let I := Finset.Icc 3 c
  let J := Finset.range (c - 2)
  let F := Nat.card P.sites.Mixed
  let s := P.coreSize
  let w := fun p : SimsCurrentSites.Higher P.layout => P.layout.weight p.val
  have hH : (∑ i ∈ I, P.height i) = H := P.sum_height_ge_three h₁ h₂
  have hfirst : (∑ j ∈ J, P.height (2 + (j + 1))) ≤ H := by
    simpa only [show ∀ j : ℕ, 2 + (j + 1) = 3 + j by omega] using (shifted_height_le P 3 (c - 2)).trans_eq hH
  have hmixed := (height_add_shifted_le P 3 (c - 2)).trans_eq hH
  rw [height_eq_size (W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl)] at hmixed
  change P.layout.layerSize 3 + (∑ j ∈ J, P.height (3 + (j+1))) ≤ H at hmixed
  have hmix : (∑ j ∈ J, P.height (3 + (j + 1))) ≤ H - P.layout.layerSize 3 := by omega
  have hrow (i : ℕ) : P.height (i + 1) + (∑ j ∈ J, P.height (i + 1 + (j + 1))) ≤
      ∑ t ∈ Finset.Ioc i c, P.height t := by
    simpa only [Finset.Icc_add_one_left_eq_Ioc] using height_add_shifted_le P (i + 1) (c - 2)
  have hhigher :
      (∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s) +
        (∑ j ∈ J, ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) ≤
        s * ∑ i ∈ I, P.height i * ∑ t ∈ Finset.Ioc i c, P.height t := by
    rw [Finset.sum_comm (s := J), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ p : SimsCurrentSites.Higher P.layout, (∑ t ∈ Finset.Ioc (w p) c, P.height t) * s := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.sum_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (hrow (w p))
      _ = ∑ i ∈ I, P.layout.layerSize i * ((∑ t ∈ Finset.Ioc i c, P.height t) * s) :=
        SimsCurrentSites.sum_higher_by_weight c P.2.1.val.property (fun i => (∑ t ∈ Finset.Ioc i c, P.height t) * s)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hsize : P.layout.layerSize i ≤ P.height i := calc
          _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right ((∑ t ∈ Finset.Ioc i c, P.height t) * s) hsize
  have hx (j : ℕ) : P.sites.positiveExcessCost W.chart.actual (j + 1) ≤
      P.height (2 + (j + 1)) * (d.choose 2 - P.layout.layerSize 2) + (P.height (3 + (j + 1)) * F +
        ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) := by
    have he := P.sites.positiveExcessCost_add_credit W.chart.actual (j + 1)
    dsimp only at he
    rw [W.radix, P.2.1.property, ← P.sites.card_mixed] at he
    exact (Nat.le_add_right _ _).trans_eq he
  have hxsum := Finset.sum_le_sum (s := J) (fun j _ => hx j)
  simp only [Finset.sum_add_distrib] at hxsum
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hxsum
  have hA := Nat.mul_le_mul_right (d.choose 2 - P.layout.layerSize 2) hfirst
  have hB := Nat.mul_le_mul_right F hmix
  rw [Nat.mul_comm (H - P.layout.layerSize 3)] at hB
  change (∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s) + _ ≤ _
  dsimp only [J, I, SimsOuterProfile.higherPairs, F, s] at hhigher hxsum hA hB ⊢
  omega

end SimsOuterProfile.Witness

namespace SimsCommonFirstDepthWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsCommonFirstDepthWindow P) (W : P.Witness G)

include S W in
/-- After paying for the remaining powers, the exponent leaves the same quadratic
metadata reserve as the terminal projection window. -/
theorem exponent_margin (htr : P.layout.layerSize 3 ≤ P.layout.layerSize 2) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    let E := (simsPowerArrayExponent P.layout P.radixExponent c - (d + r) * t) +
      (simsCommonFirstJointKeyExponent d r t + (P.sites.higherLeadingCost P.radixExponent +
        ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)))
    (E : ℝ) + ((m - d : ℕ) : ℝ)^2 / 3 ≤ higmanExponent (m + 1) - m - m := by
  intro r t E
  let z := m - d
  let H := z - r
  let T := P.higherPairs
  let F := Nat.card P.sites.Mixed
  let s := P.coreSize
  let p := simsPowerArrayExponent P.layout P.radixExponent c
  let tail := P.sites.higherLeadingCost P.radixExponent +
    ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)
  have h₁ := S.binaryFirst
  have h₂ := S.binarySecond
  have hc := S.cutoff
  have hlow := S.lower
  have hhigh := S.upper
  have hz : 1024 ≤ z := S.heightBound
  have hrz := first_second_size_le P (by omega : 2 ≤ c)
  have hm : m = d + z := by dsimp [z]; omega
  have hzr : z = r + H := by dsimp [H, r, z]; omega
  have hs3 := P.sum_height_ge_three h₁ h₂
  rw [split_heights hc, SimsOuterProfile.Witness.height_eq_size
    (W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl)] at hs3
  change t + (∑ j ∈ Finset.Icc 4 c, P.height j) = H at hs3
  have htH : t ≤ H := by omega
  have htr' : t ≤ r := htr
  have ht : 2 ≤ t := S.thirdLower
  have hp : p = d*z + r*H + T := W.commonFirst_power_eq hc h₁ h₂
  have hpmin : (d+r)*t ≤ p := by
    rw [Nat.add_mul, hp]
    have h := Nat.mul_le_mul_left d (show t ≤ z by omega)
    have h' := Nat.mul_le_mul_left r htH
    omega
  have he : E = p + d + (r-t)*(d.choose 2-r) + tail := by
    change p - (d+r)*t + (simsCommonFirstJointKeyExponent d r t + tail) = _
    unfold simsCommonFirstJointKeyExponent
    rw [Nat.add_comm r d]
    omega
  have htail : tail ≤ H*(d.choose 2-r) + F*(H-t) + s*T := W.commonFirst_continuation_le h₁ h₂
  have hC : 4*((s+1)*T + F*(H-t)) ≤ 4*((t-2)*d.choose 2 + r*(r-t)) + z^2 := S.continuation
  obtain ⟨_, hrD, _⟩ := SimsTerminalProjectionWindow.choose_bounds hz hlow hhigh (show r ≤ z by omega)
  have hcap : E ≤ (z-t)*(d.choose 2-r) + d*z + r*H + d + ((s+1)*T+F*(H-t)) := by
    rw [show z-t = (r-t)+H by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  let K := (s+1)*T+F*(H-t)
  change E ≤ (z-t)*(d.choose 2-r) + d*z + r*H+d+K at hcap
  change 4*K ≤ _ at hC
  have hcap' := (Nat.cast_le (α := ℝ)).mpr hcap
  have hC' := (Nat.cast_le (α := ℝ)).mpr hC
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_choose_two,
    Nat.cast_sub hrD, Nat.cast_sub (show t ≤ z by omega), Nat.cast_sub htr', Nat.cast_sub ht] at hcap' hC'
  have hz' : (z : ℝ) = r+H := by exact_mod_cast hzr
  have hH : (H : ℝ) = z-r := by linarith only [hz']
  rw [hH] at hcap'
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by dsimp [z] at hz; omega)
  have hh := SimsTerminalProjectionWindow.numeric_margin hz hlow hhigh hzr (E := E) (by
    nlinarith only [hcap', hC', hd, (show 0 ≤ (r : ℝ) by positivity)])
  change (E : ℝ) + (z : ℝ)^2 / 3 ≤ _
  conv_rhs => rw [hm]
  simpa only [Nat.cast_add] using hh

include S in
theorem gWith_le : (gWith (fun G => ∃ W : P.Witness G, W.HasCommonFirstFactor) (2^m) : ℝ) ≤
    2 ^ (higmanExponent (m+1) - m - m - ((m-d : ℕ) : ℝ)^2/3) := by
  classical
  let L := {G : FiniteGrp.{0} | Nat.card G = 2^m ∧ ∃ W : P.Witness G, W.HasCommonFirstFactor}
  by_cases hL : L.Nonempty
  case neg =>
    have h := Set.not_nonempty_iff_eq_empty.mp hL
    unfold gWith
    change ((Quotient.mk _ '' L).ncard : ℝ) ≤ _
    rw [h, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨G, hG, W, D, J, α, B, _, hB, _⟩ := hL
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have htr := LinearMap.finrank_le_finrank_of_surjective hB
  simp only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at htr
  have hcount := gWith_simsCommonFirstStoredPowerOuterProfile_le W S.binaryFirst S.binarySecond
    (W.higher_radix_one_of_binaryFirst S.binaryFirst (u := 2) le_rfl)
  rw [P.2.1.property] at hcount
  have h' := (Nat.cast_le (α := ℝ)).mpr hcount
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h'
  exact h'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_sub_iff_add_le.mpr (S.exponent_margin W htr)))

end SimsCommonFirstDepthWindow

private theorem higherPairs_le_height_tail (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (h₃ : ∀ j, P.radixExponent 3 j = 1) (hc : 3 ≤ c) :
    let H := m-d-P.layout.layerSize 2
    P.higherPairs ≤ H*(H-P.layout.layerSize 3) := by
  intro H
  have h := P.sum_height_ge_three h₁ h₂
  have ht := h
  rw [split_heights hc, SimsOuterProfile.Witness.height_eq_size h₃] at ht
  change P.layout.layerSize 3 + (∑ j ∈ Finset.Icc 4 c, P.height j) = H at ht
  have hu : (∑ j ∈ Finset.Icc 4 c, P.height j) = H-P.layout.layerSize 3 := by omega
  calc
    _ ≤ ∑ i ∈ Finset.Icc 3 c, P.height i * (H-P.layout.layerSize 3) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      rw [← hu]
      apply Finset.sum_le_sum_of_subset
      intro j hj
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; have := (Finset.mem_Ioc.mp hj).1; omega,
        (Finset.mem_Ioc.mp hj).2⟩
    _ = _ := by rw [← Finset.sum_mul, h]

private theorem depth_numeric {d z r t H u s : ℕ}
    (hz : 1024 ≤ z) (hd : 19*z ≤ 10*d) (hzr : z=r+H) (hH : H=t+u)
    (ht : 2 ≤ t) (hs : 2*s ≤ z+8) (hu : u+4 ≤ 3*t) :
    4*((s*z+H)*u) ≤ 4*((t-2)*d.choose 2+r*(r-t))+z^2 := by
  have hz' : (1024 : ℝ) ≤ z := by exact_mod_cast hz
  have hd' : 19*(z : ℝ) ≤ 10*d := by exact_mod_cast hd
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hu' : (u : ℝ)+4 ≤ 3*t := by exact_mod_cast hu
  have hHle : (H : ℝ) ≤ z := by exact_mod_cast (show H ≤ z by omega)
  have hs' : 2*(s : ℝ) ≤ z+8 := by exact_mod_cast hs
  have hz0 : 0 ≤ (z : ℝ) := by positivity
  have hzsq := mul_nonneg (sub_nonneg.mpr hz') hz0
  have hcost : 100*((s : ℝ)*z+H) ≤ 51*(z : ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs' hz0, hHle, hzsq]
  have hdsq : (19*(z : ℝ)/10)^2 ≤ (d : ℝ)^2 := by
    rw [sq, sq]; apply mul_le_mul <;> linarith
  have hD : 7*(z : ℝ)^2 ≤ 4*(d.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    have hd0 : 1 ≤ (d : ℝ) := by linarith
    have huD : (19*(z : ℝ)/10)*(19*z/10-1) ≤ (d : ℝ)*(d-1) := by apply mul_le_mul <;> linarith
    nlinarith only [huD, hzsq]
  have h₁ := mul_le_mul_of_nonneg_right hcost (show 0 ≤ (u : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr ht')
  have h₃ := mul_le_mul_of_nonneg_right hu' (sq_nonneg (z : ℝ))
  have hfin : 4*(((s : ℝ)*z+H)*u) ≤ 4*(((t : ℝ)-2)*(d.choose 2 : ℕ)+r*((r-t : ℕ) : ℝ))+(z : ℝ)^2 := by
    by_cases hbig : 6 ≤ t
    · have hfour := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ t by exact_mod_cast hbig) (sq_nonneg (z : ℝ))
      nlinarith only [h₁, h₂, h₃, hfour, (show 0 ≤ (r : ℝ)*((r-t : ℕ) : ℝ) by positivity), sq_nonneg (z : ℝ)]
    · have hr : 15*z ≤ 16*r := by omega
      have hrt : 15*z ≤ 16*(r-t) := by omega
      have hr' : 15*(z : ℝ) ≤ 16*r := by exact_mod_cast hr
      have hrt' : 15*(z : ℝ) ≤ 16*((r-t : ℕ) : ℝ) := by exact_mod_cast hrt
      have hp := mul_le_mul hr' hrt' (by positivity) (by positivity)
      have htwo := mul_le_mul_of_nonneg_right ht' (sq_nonneg (z : ℝ))
      nlinarith only [h₁, h₂, h₃, hp, htwo, sq_nonneg (z : ℝ)]
  have htval : ((t-2 : ℕ) : ℝ) = (t : ℝ)-2 := by rw [Nat.cast_sub ht]; norm_num
  rw [← htval] at hfin
  exact_mod_cast hfin

/-- At small core size, a third layer of height t pays for up to 3t-4 further
units of height, with no restriction on how those units are distributed. -/
theorem simsCommonFirstDepthWindow_of_smallCore {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hs : 2*P.coreSize ≤ m-d+8)
    (hu : m-d-P.layout.layerSize 2-P.layout.layerSize 3+4 ≤ 3*P.layout.layerSize 3) :
    SimsCommonFirstDepthWindow P := by
  refine ⟨hc, h₁, h₂, ht, hz, hlo, hhi, ?_⟩
  let z := m-d
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let H := z-r
  let u := H-t
  let s := P.coreSize
  have h₃ := W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl
  have hrz := first_second_size_le P (by omega : 2 ≤ c)
  have hzr : z = r+H := by dsimp [z,r,H]; omega
  have hH : H=t+u := by
    have h := P.sum_height_ge_three h₁ h₂
    rw [split_heights hc, SimsOuterProfile.Witness.height_eq_size h₃] at h
    change t + (∑ j ∈ Finset.Icc 4 c, P.height j) = H at h
    dsimp only [u]; omega
  have hT : P.higherPairs ≤ H*u := higherPairs_le_height_tail h₁ h₂ h₃ hc
  have hF : Nat.card P.sites.Mixed ≤ s*r := by
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hcharge : (s+1)*P.higherPairs+Nat.card P.sites.Mixed*u ≤ (s*z+H)*u := calc
    _ ≤ (s+1)*(H*u)+(s*r)*u := Nat.add_le_add (Nat.mul_le_mul_left _ hT) (Nat.mul_le_mul_right _ hF)
    _ = _ := by rw [hzr]; ring
  exact (Nat.mul_le_mul_left 4 hcharge).trans (depth_numeric hz hlo hzr hH ht hs hu)

/-- At terminal depth the common-first count pays no mixed-site charge. -/
theorem simsCommonFirstDepthWindow_of_terminal {P : SimsOuterProfile m d 3}
    {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (ht : 2 ≤ P.layout.layerSize 3) (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d)) :
    SimsCommonFirstDepthWindow P := by
  refine ⟨le_rfl, h₁, h₂, ht, hz, hlo, hhi, ?_⟩
  have ho := SimsTerminalProjectionWindow.orderExponent_eq_of_binary W h₁ h₂
  have he : m-d-P.layout.layerSize 2-P.layout.layerSize 3 = 0 := by omega
  simp [SimsOuterProfile.higherPairs, he]

end Erdos1160.Higman
