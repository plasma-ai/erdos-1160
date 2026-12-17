module

public import Erdos1160.HigmanSimsOffCriticalBinaryUnion

/-!
# Higher-height coverage for the near-triangular second rank
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- In the triangular complement the outside pair count exceeds the scaled
higher-layer cost by at least H*z. -/
private theorem triangular_outsidePairs {d z r s H u : ℕ}
    (hs : 96 ≤ s) (hzr : r + H = z) (hdu : 2 * z ≤ d + u)
    (hlin : 2 * u + 6 * s + 5 ≤ H) (htri : ¬ r + 4 ≤ (s - 1).choose 2) :
    s * (s + 1) * z + H * z ≤ (d - s).choose 2 := by
  have hsd : s ≤ d := by omega
  have htri' : (s - 1).choose 2 ≤ r + 3 := by omega
  have htriR : (↑((s-1).choose 2) : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast htri'
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at htriR
  have hss : (s : ℝ) * (s + 1) ≤ 2 * r + 4 * s + 4 := by nlinarith only [htriR]
  have hzrR : (r : ℝ) + H = z := by exact_mod_cast hzr
  have hduR : 2 * (z : ℝ) ≤ d + u := by exact_mod_cast hdu
  have hlR : 2 * (u : ℝ) + 6 * s + 5 ≤ H := by exact_mod_cast hlin
  let v := 2 * (z : ℝ) - u - s
  have hv : 1 ≤ v := by dsimp only [v]; linarith only [hzrR, hlR,
    (Nat.cast_nonneg (α := ℝ) r), (Nat.cast_nonneg (α := ℝ) s), (Nat.cast_nonneg (α := ℝ) u)]
  have hx : v ≤ (d : ℝ) - s := by dsimp only [v]; linarith only [hduR]
  have hprod := mul_le_mul hx (sub_le_sub_right hx 1) (sub_nonneg.mpr hv) (by linarith only [hx, hv])
  have h0 : 0 ≤ ((u : ℝ) + s) * (u + s + 1) := by positivity
  have hss' := mul_le_mul_of_nonneg_right hss (Nat.cast_nonneg (α := ℝ) z)
  have hlin' := mul_le_mul_of_nonneg_right hlR (Nat.cast_nonneg (α := ℝ) z)
  have hzr' := congrArg (fun x : ℝ => x * z) hzrR
  have hQ : (s : ℝ) * (s + 1) * z + H * z ≤ ((d-s).choose 2 : ℕ) := by
    rw [Nat.cast_choose_two, Nat.cast_sub hsd]
    dsimp only [v] at hprod
    nlinarith only [hprod, h0, hss', hlin', hzr']
  exact_mod_cast hQ

/-- Either the intrinsic core supplies low-rank rows or the realized height
forces the raw breadth credit to pay for the continuation. -/
theorem simsVariableWedge_or_rawPairs_of_higherHeight {m d c : ℕ} {P : SimsOuterProfile m d c}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hz : 65536 ≤ m - d) (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d))
    (hlin : 2 * (2 * (m - d) - d) + 6 * P.coreSize + 5 ≤ m - d - P.layout.layerSize 2)
    (hsq : 5 * P.coreSize * (m - d) ≤ (m - d - P.layout.layerSize 2) ^ 2) :
    HasSimsVariableWedgeLeastCoreProfile m G ∨ HasSimsRawBreadthPairs m G := by
  let z := m - d
  let r := P.layout.layerSize 2
  let H := z - r
  let s := P.coreSize
  let B := P.totalBreadth
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hzr : r + H = z := Nat.add_sub_of_le hrz
  change 2 * (2 * z - d) + 6 * s + 5 ≤ H at hlin
  change 5 * s * z ≤ H ^ 2 at hsq
  have hH : H ≤ s * B := W.higherHeight_le_core_mul_totalBreadth h₁ h₂
  by_cases hs : s ≤ 95
  · have hcore' : 4 * s * (s+1) ≤ z := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs) (Nat.add_le_add_right hs 1)
      change 65536 ≤ z at hz
      omega
    have hb : 4 ≤ B := by
      by_contra! h
      have h' := Nat.mul_le_mul_left s (by omega : B ≤ 3)
      omega
    exact Or.inr ⟨d, c, P, W, hcm, (simsRawBreadthDepthWindow_of_smallCore W hc h₁ h₂
      (by omega) hlo hhi hcore' hb).toPairWindow⟩
  have hwide : 5 * (m - d) ≤ 3 * d := by omega
  by_cases ht : r + 4 ≤ (s - 1).choose 2
  · exact Or.inl ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, S,
      ⟨hwide, h₁, h₂, by omega, ht⟩, hcore⟩
  have hQ := triangular_outsidePairs (by omega : 96 ≤ s) hzr
    (by omega : 2 * z ≤ d + (2 * z - d)) hlin ht
  have hfirst := Nat.mul_le_mul_left ((s + 1) * z) hH
  have hmul := Nat.mul_le_mul_right H hH
  have hscaled : s * (5 * z) ≤ s * (B * H) := by nlinarith only [hsq, hmul]
  have hfive := Nat.le_of_mul_le_mul_left hscaled (by omega : 0 < s)
  have hpay := Nat.mul_le_mul_right z hfive
  have hQ' := Nat.mul_le_mul_right B hQ
  have hbudget : (s + 1) * z * H + 5 * z ^ 2 ≤ (d-s).choose 2 * B := by
    nlinarith only [hfirst, hpay, hQ']
  have hdepth : SimsRawBreadthDepthWindow P := ⟨hc, h₁, h₂, by omega, hlo, hhi, hbudget⟩
  exact Or.inr ⟨d, c, P, W, hcm, hdepth.toPairWindow⟩

/-- A rank-only version uses the fourth power of the higher height. This
makes the coverage condition independent of the choice of intrinsic core. -/
theorem simsVariableWedge_or_rawPairs_of_quartic_height {m d c : ℕ} {P : SimsOuterProfile m d c}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hz : 65536 ≤ m - d) (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d))
    (hlin : 108 * (m - d) ≤
      (m - d - P.layout.layerSize 2 - (2 * (2 * (m - d) - d) + 5)) ^ 2)
    (hfour : 75 * (m - d) ^ 3 ≤ (m - d - P.layout.layerSize 2) ^ 4) :
    HasSimsVariableWedgeLeastCoreProfile m G ∨ HasSimsRawBreadthPairs m G := by
  let z := m - d
  let H := z - P.layout.layerSize 2
  let u := 2 * z - d
  let s := P.coreSize
  have hwide : 5 * (m - d) ≤ 3 * d := by omega
  by_cases hw : 96 ≤ s ∧ P.layout.layerSize 2 + 4 ≤ (s - 1).choose 2
  · exact Or.inl ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, S,
      ⟨hwide, h₁, h₂, hw.1, hw.2⟩, hcore⟩
  have hr := SimsOuterProfile.Witness.secondRank_le_orderComplement (P := P) hc h₁ h₂
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) hr
    (by omega : s ≤ 95 ∨ ¬ P.layout.layerSize 2 + 4 ≤ (s - 1).choose 2)
  change 108 * z ≤ (H - (2 * u + 5))^2 at hlin
  change 75 * z^3 ≤ H^4 at hfour
  have hU : 2 * u + 5 ≤ H := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le, Nat.zero_pow (by decide)] at hlin
    change 65536 ≤ z at hz
    omega
  have hdif : 6 * s ≤ H - (2 * u + 5) := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    nlinarith only [hlin, hsq]
  have hcost : 5 * s * z ≤ H^2 := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    nlinarith only [Nat.mul_le_mul_right (z^2) hsq, hfour]
  exact simsVariableWedge_or_rawPairs_of_higherHeight W S hcore hc hcm h₁ h₂ hz hlo hhi
    (by change 2 * u + 6 * s + 5 ≤ H; omega) hcost

end Erdos1160.Higman
