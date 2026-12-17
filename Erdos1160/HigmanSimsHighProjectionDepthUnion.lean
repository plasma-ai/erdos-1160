module

public import Erdos1160.HigmanSimsHighProjectionDepth
import all Erdos1160.HigmanSimsCommonFirstDepthUnion

/-!
# Pool higher-rank nonterminal projections with the common-first and terminal counts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- A realized higher-rank projected chart whose continuation fits the depth allowance. -/
def HasSimsHighProjectionDepth (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d c : ℕ) (P : SimsOuterProfile m d c) (W : P.Witness G), c ≤ m ∧
    SimsHighProjectionDepthWindow P ∧ W.HasHighMixedProjection

/-- A chart in both numerical windows belongs to their union regardless of
which scalar action occurs in the group. -/
theorem mixedDepth_cover_of_windows {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hcm : c ≤ m) (S : SimsCommonFirstDepthWindow P) (U : SimsHighProjectionDepthWindow P) :
    HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G := by
  have h₃ := W.higher_radix_one_of_binaryFirst S.binaryFirst (u := 2) le_rfl
  have he : P.height 3 = P.layout.layerSize 3 := by
    change (∑ j, P.radixExponent (2+1) j) = _
    simp [h₃]
  rcases W.high_or_low_mixedProjection S.binaryFirst S.binarySecond (he ▸ S.thirdLower) with h | ⟨D, J, hJ⟩
  · exact Or.inr ⟨d,c,P,W,hcm,U,h⟩
  · obtain ⟨⟨α, L, hα, hL, hf⟩, _⟩ := SimsOuterProfile.Witness.commonFirst_of_low_binary J hJ S.thirdLower h₃
    exact Or.inl ⟨d,c,P,W,hcm,S,D,J,α,L,hα,hL,hf⟩

/-- Count the complete realized class with no relation between third rank and
depth once the aggregate core-height bounds hold. -/
theorem mixedDepth_cover_of_core_height {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hs : (P.coreSize+1)*(m-d-P.layout.layerSize 2) ≤ m-d)
    (hh : 2*(m-d-P.layout.layerSize 2) ≤ m-d) :
    HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G := by
  obtain ⟨S,U⟩ := simsMixedDepthWindows_of_core_height W hc h₁ h₂ ht hz hlo hhi hs hh
  exact mixedDepth_cover_of_windows W hcm S U

/-- Both mixed-action branches are counted across this range of higher heights.
The least-core count handles larger cores when the higher height is three. -/
theorem mixedDepth_cover_of_core {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3)
    (hH : 3 ≤ m-d-P.layout.layerSize 2)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hs : (m-d-P.layout.layerSize 2-1)*P.coreSize ≤ m-d+8)
    (hdepth : 9*(m-d-P.layout.layerSize 2) ≤ m-d)
    (hu : m-d-P.layout.layerSize 2-P.layout.layerSize 3+4 ≤ 3*P.layout.layerSize 3) :
    HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G := by
  have hs' : 2*P.coreSize ≤ m-d+8 :=
    (Nat.mul_le_mul_right P.coreSize (by omega : 2 ≤ m-d-P.layout.layerSize 2-1)).trans hs
  exact mixedDepth_cover_of_windows W hcm (simsCommonFirstDepthWindow_of_smallCore W hc h₁ h₂ ht hz hlo hhi hs' hu)
    (simsHighProjectionDepthWindow_of_core W hc h₁ h₂ ht hz hlo hhi hs hdepth)

/-- A third layer of rank two and one more unit of height fits a counted family
at every core size on an intrinsic least-core chart. -/
theorem thirdRankTwo_heightThree_cover {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (B : SimsPrescribedFirstSecond G) (hcore : P.coreSize = B.flag.length) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (ht : P.layout.layerSize 3 = 2) (hH : m - d - P.layout.layerSize 2 = 3)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d)) :
    (HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G) ∨ HasSimsLargeLeastCoreProfile m G := by
  by_cases hs : 2 * P.coreSize ≤ m-d+8
  · exact Or.inl (mixedDepth_cover_of_core W hc hcm h₁ h₂ (by omega) (by omega) hz hlo hhi
      (by simpa only [hH, Nat.reduceSub] using hs) (by omega) (by omega))
  · have hr := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
    have hlarge : SimsLargeLeastCoreShape P := ⟨by omega, h₁, h₂, by omega, by omega⟩
    exact Or.inr ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, B, hlarge, hcore⟩

private def depthBranch (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  ∃ W : P.Witness G, terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P ∧ W.HasCommonFirstFactor ∨
    SimsHighProjectionDepthWindow P ∧ W.HasHighMixedProjection

private theorem depthBranch_count
    (h : terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P ∨ SimsHighProjectionDepthWindow P) :
    (gWith (depthBranch P) (2^m) : ℝ) ≤ ((m : ℝ)+1)^3*2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  classical
  by_cases ht : terminalAtCutoff P
  · obtain ⟨rfl, S⟩ := ht
    exact ((Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover (P := depthBranch P)
      (Q := fun G => Nonempty (P.Witness G)) (n := 2^m) (by rintro G _ ⟨W, _⟩; exact ⟨W⟩))).trans S.gWith_le
  by_cases hh : SimsHighProjectionDepthWindow P
  case neg =>
    have hcf := (h.resolve_left ht).resolve_right hh
    refine ((Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover (P := depthBranch P)
      (Q := branch P) (n := 2^m) ?_)).trans (branch_count (Or.inr hcf))
    rintro G _ ⟨W, hW⟩
    exact ⟨W, Or.inr ((hW.resolve_left ht).resolve_right (fun h => hh h.1))⟩
  let X := (2:ℝ)^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3)
  let K := (m+1)^3-1
  have hK : (K : ℝ)+1 = ((m : ℝ)+1)^3 := by
    have hp : 1 ≤ (m+1)^3 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos m) _)
    dsimp only [K]
    rw [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    ring
  have hhigh : (gWith (fun G => ∃ W : P.Witness G, W.HasHighMixedProjection) (2^m) : ℝ) ≤ (K : ℝ)*X := hh.gWith_le
  by_cases hf : SimsCommonFirstDepthWindow P
  case neg =>
    refine ((Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover (P := depthBranch P)
      (Q := fun G => ∃ W : P.Witness G, W.HasHighMixedProjection) (n := 2^m) ?_)).trans (hhigh.trans ?_)
    · rintro G _ ⟨W, hW⟩
      exact ⟨W, ((hW.resolve_left ht).resolve_left (fun h => hf h.1)).2⟩
    · rw [← hK]
      exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [X]; positivity)
  let A : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => ∃ W : P.Witness G, W.HasHighMixedProjection, fun G => ∃ W : P.Witness G, W.HasCommonFirstFactor]
  have hcov := gWith_le_sum_of_order_cover A (P := depthBranch P) (n := 2^m) (by
    rintro G _ ⟨W, hW⟩
    rcases hW.resolve_left ht with h | h
    · exact ⟨1,W,h.2⟩
    · exact ⟨0,W,h.2⟩)
  rw [Fin.sum_univ_two] at hcov
  calc
    _ ≤ (gWith (A 0) (2^m) : ℝ) + gWith (A 1) (2^m) := by exact_mod_cast hcov
    _ ≤ (K : ℝ)*X+X := add_le_add hhigh hf.gWith_le
    _ = _ := by rw [← hK, add_mul, one_mul]

/-- One metadata and generating-rank sum covers the terminal, common-first and
higher-rank projected depths. -/
theorem gWith_simsMixedDepthUnion_le_higman (m : ℕ) :
    (gWith (fun G => HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G) (2^m) : ℝ) ≤
      2^(higmanExponent (m+1)-m-m) := by
  classical
  let B := higmanExponent (m+1)-m-m
  let M := m+1
  let K := {k : Fin (m+1) × Fin (m+1) // 1024 ≤ m-k.1.val ∧ 10*k.1.val ≤ 21*(m-k.1.val) ∧ 3 ≤ k.2.val}
  let : Fintype K := Fintype.ofFinite _
  let S (k : K) (G : FiniteGrp.{0}) := ∃ P : SimsOuterProfile m k.val.1.val k.val.2.val, depthBranch P G
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have hK (k : K) : (gWith (S k) (2^m) : ℝ) ≤ 2^B/(M : ℝ)^2 := by
    let d := k.val.1.val
    let c := k.val.2.val
    let z := m-d
    let C := (z : ℝ)^2/3
    let I := {P : SimsOuterProfile m d c // terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P ∨ SimsHighProjectionDepthWindow P}
    let : Fintype I := Fintype.ofFinite _
    have hsum : gWith (S k) (2^m) ≤ ∑ i : I, gWith (depthBranch i.val) (2^m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨P, W, h⟩
      exact ⟨⟨P, h.imp_right (fun hj => hj.imp And.left And.left)⟩, W, h⟩
    have hbits := (Nat.mul_le_mul_left (M^5) (show Nat.card I ≤ Nat.card (SimsOuterProfile m d c) from
      Nat.card_le_card_of_injective _ Subtype.val_injective)).trans (card_depthProfiles_mul_choices_le
      (show m = d+z by have := k.val.1.isLt; dsimp [d,z]; omega) k.property.1 k.property.2.1
      k.property.2.2 (Nat.le_of_lt_succ k.val.2.isLt))
    have hcast : (M : ℝ)^5 * Nat.card I ≤ (2 : ℝ)^C := by
      have h : (M : ℝ)^5 * Nat.card I ≤ (2 : ℝ)^(z^2/3) := by exact_mod_cast hbits
      rw [← Real.rpow_natCast (2 : ℝ) (z^2/3)] at h
      apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
      exact_mod_cast Nat.div_mul_le_self (z^2) 3
    have hcount (i : I) : (gWith (depthBranch i.val) (2^m) : ℝ) ≤ (M : ℝ)^3 * 2^(B-C) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using depthBranch_count i.property
    apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    calc
      _ ≤ (∑ i : I, (gWith (depthBranch i.val) (2^m) : ℝ)) * (M : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (sq_nonneg _)
      _ ≤ (∑ _ : I, (M : ℝ)^3*(2:ℝ)^(B-C))*(M:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hcount i) (sq_nonneg _)
      _ = ((M : ℝ)^5 * Nat.card I)*2^(B-C) := by simp [Nat.card_eq_fintype_card]; ring
      _ ≤ 2^C*2^(B-C) := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
  have hcover : gWith (fun G => HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G) (2^m) ≤
      ∑ k : K, gWith (S k) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG (⟨d, P, ⟨W⟩, hP⟩ | ⟨d, c, P, W, hc, hP, hW⟩ | ⟨d, c, P, W, hc, hP, hW⟩)
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨3, by omega⟩), hz, hP.upper, le_rfl⟩, P, W, Or.inl ⟨rfl, hP⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨c, by omega⟩), hz, hP.upper, hP.cutoff⟩, P, W, Or.inr (Or.inl ⟨hP, hW⟩)⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨c, by omega⟩), hz, hP.upper, hP.cutoff⟩, P, W, Or.inr (Or.inr ⟨hP,hW⟩)⟩
  have hsize : Nat.card K ≤ M^2 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (by
    simp [M, sq])
  calc
    _ ≤ ∑ k : K, (gWith (S k) (2^m) : ℝ) := by exact_mod_cast hcover
    _ ≤ ∑ _ : K, ((2:ℝ)^B/(M:ℝ)^2) := Finset.sum_le_sum fun k _ => hK k
    _ = (Nat.card K : ℝ)*(2^B/(M:ℝ)^2) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (M:ℝ)^2*(2^B/(M:ℝ)^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

end Erdos1160.Higman

namespace Erdos1160

/-- The middle-rank complement additionally excludes the counted higher-rank projected continuations. -/
def NonabelianMiddleRankAfterMixedDepthBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
    ¬Higman.HasSimsLargeLeastCoreProfile n G ∧
    ¬((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
      Higman.HasSimsTerminalProjectionWindow n G ∨ Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G)) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_mixedDepth_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterMixedDepthBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) :=
  nonabelianMiddleRankPowerBound_of_counted_family _ (fun n hn =>
    Higman.gWith_simsSmallCoreTails_or_family_le_higman hn _ (Higman.gWith_simsMixedDepthUnion_le_higman n)) h

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_mixedDepth_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_mixedDepth_remainder
