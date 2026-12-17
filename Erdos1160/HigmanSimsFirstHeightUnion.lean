module

public import Erdos1160.HigmanSimsFirstHeightBudget
public import Erdos1160.HigmanSimsOrderedMixedWindow
public import Erdos1160.HigmanSimsOffCriticalBinaryUnion
import all Erdos1160.HigmanSimsHighProjectionDepthUnion
import all Erdos1160.HigmanSimsCommonFirstDepthUnion

/-!
# Pool ordered mixed sites with the first-height and mixed-action families
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

private def fullAtCutoff (P : SimsOuterProfile m d c) : Prop :=
  SimsOrderedMixedWindow P ∨ SimsFirstHeightWindow P ∨ SimsRawBreadthPairWindow P

private def heightPairOrMixedBranch (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  fullAtCutoff P ∧ Nonempty (P.Witness G) ∨ depthBranch P G

private theorem heightPairOrMixedBranch_count (h : fullAtCutoff P ∨
    terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P ∨ SimsHighProjectionDepthWindow P) :
    (gWith (heightPairOrMixedBranch P) (2^m) : ℝ) ≤
      ((m : ℝ)+1)^3*2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  by_cases hraw : fullAtCutoff P
  · have hcover := gWith_le_of_order_cover (P := heightPairOrMixedBranch P) (Q := fun G => Nonempty (P.Witness G))
      (n := 2^m) (by rintro G _ (hG | ⟨W,_⟩); exact hG.2; exact ⟨W⟩)
    have hfixed : (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤
        (2:ℝ)^(higmanExponent (m+1)-m-m-((m-d : ℕ):ℝ)^2/3) :=
      hraw.elim (fun h => h.gWith_le) (fun h => h.elim (fun h => h.gWith_le) (fun h => h.gWith_le))
    refine ((Nat.cast_le (α := ℝ)).mpr hcover).trans (hfixed.trans ?_)
    apply le_mul_of_one_le_left (by positivity)
    exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  · have hcover := gWith_le_of_order_cover (P := heightPairOrMixedBranch P) (Q := depthBranch P) (n := 2^m)
      (by intro G _ hG; exact hG.resolve_left (fun he => hraw he.1))
    exact ((Nat.cast_le (α := ℝ)).mpr hcover).trans (depthBranch_count (h.resolve_left hraw))

/-- The ordered mixed sites, first-height and mixed-action families share one metadata sum. -/
theorem gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman (m : ℕ) :
    (gWith (fun G => HasSimsOrderedMixedProfile m G ∨ HasSimsFirstHeightProfile m G ∨ HasSimsRawBreadthPairs m G ∨ HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G) (2^m) : ℝ) ≤
      2^(higmanExponent (m+1)-m-m) := by
  classical
  let B := higmanExponent (m+1)-m-m
  let M := m+1
  let K := {k : Fin (m+1) × Fin (m+1) // 1024 ≤ m-k.1.val ∧ 10*k.1.val ≤ 21*(m-k.1.val) ∧ 3 ≤ k.2.val}
  let : Fintype K := Fintype.ofFinite _
  let S (k : K) (G : FiniteGrp.{0}) := ∃ P : SimsOuterProfile m k.val.1.val k.val.2.val, heightPairOrMixedBranch P G
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have hK (k : K) : (gWith (S k) (2^m) : ℝ) ≤ 2^B/(M : ℝ)^2 := by
    let d := k.val.1.val
    let c := k.val.2.val
    let z := m-d
    let C := (z : ℝ)^2/3
    let I := {P : SimsOuterProfile m d c // fullAtCutoff P ∨ terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P ∨ SimsHighProjectionDepthWindow P}
    let : Fintype I := Fintype.ofFinite _
    have hsum : gWith (S k) (2^m) ≤ ∑ i : I, gWith (heightPairOrMixedBranch i.val) (2^m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨P, hP⟩
      rcases hP with h | ⟨W,h⟩
      · exact ⟨⟨P,Or.inl h.1⟩,Or.inl h⟩
      · exact ⟨⟨P,Or.inr (h.imp_right fun hj => hj.imp And.left And.left)⟩,Or.inr ⟨W,h⟩⟩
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
    have hcount (i : I) : (gWith (heightPairOrMixedBranch i.val) (2^m) : ℝ) ≤ (M : ℝ)^3 * 2^(B-C) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using heightPairOrMixedBranch_count i.property
    apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    calc
      _ ≤ (∑ i : I, (gWith (heightPairOrMixedBranch i.val) (2^m) : ℝ)) * (M : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (sq_nonneg _)
      _ ≤ (∑ _ : I, (M : ℝ)^3*(2:ℝ)^(B-C))*(M:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hcount i) (sq_nonneg _)
      _ = ((M : ℝ)^5 * Nat.card I)*2^(B-C) := by simp [Nat.card_eq_fintype_card]; ring
      _ ≤ 2^C*2^(B-C) := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
  have hcover : gWith (fun G => HasSimsOrderedMixedProfile m G ∨ HasSimsFirstHeightProfile m G ∨ HasSimsRawBreadthPairs m G ∨ HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G) (2^m) ≤
      ∑ k : K, gWith (S k) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG (⟨d,c,P,⟨W⟩,hc,hP⟩ | ⟨d,c,P,⟨W⟩,hc,hP⟩ | ⟨d,c,P,W,hc,hP⟩ | ⟨d, P, ⟨W⟩, hP⟩ | ⟨d, c, P, W, hc, hP, hW⟩ | ⟨d, c, P, W, hc, hP, hW⟩)
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d,by omega⟩,⟨c,by omega⟩),hz,hP.upper,hP.cutoff⟩,P,Or.inl ⟨Or.inl hP,⟨W⟩⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d,by omega⟩,⟨c,by omega⟩),hz,hP.upper,hP.cutoff⟩,P,Or.inl ⟨Or.inr (Or.inl hP),⟨W⟩⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d,by omega⟩,⟨c,by omega⟩),hz,hP.upper,hP.cutoff⟩,P,Or.inl ⟨Or.inr (Or.inr hP),⟨W⟩⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨3, by omega⟩), hz, hP.upper, le_rfl⟩, P, Or.inr ⟨W, Or.inl ⟨rfl, hP⟩⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨c, by omega⟩), hz, hP.upper, hP.cutoff⟩, P, Or.inr ⟨W, Or.inr (Or.inl ⟨hP, hW⟩)⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨c, by omega⟩), hz, hP.upper, hP.cutoff⟩, P, Or.inr ⟨W, Or.inr (Or.inr ⟨hP,hW⟩)⟩⟩
  have hsize : Nat.card K ≤ M^2 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (by
    simp [M, sq])
  calc
    _ ≤ ∑ k : K, (gWith (S k) (2^m) : ℝ) := by exact_mod_cast hcover
    _ ≤ ∑ _ : K, ((2:ℝ)^B/(M:ℝ)^2) := Finset.sum_le_sum fun k _ => hK k
    _ = (Nat.card K : ℝ)*(2^B/(M:ℝ)^2) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (M:ℝ)^2*(2^B/(M:ℝ)^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

/-- The first-height, binary breadth and mixed-action families share one metadata sum. -/
theorem gWith_simsFirstHeight_or_rawPairs_or_mixedDepth_le_higman (m : ℕ) :
    (gWith (fun G => HasSimsFirstHeightProfile m G ∨ HasSimsRawBreadthPairs m G ∨ HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G) (2^m) : ℝ) ≤
      2^(higmanExponent (m+1)-m-m) := by
  refine le_trans ?_ (gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman m)
  exact (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover fun _ _ hG => Or.inr hG)

end Erdos1160.Higman


namespace Erdos1160

/-- The remaining middle ranks after counting the ordered mixed sites and the earlier families. -/
def NonabelianMiddleRankAfterOrderedMixedBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
    ¬(Higman.HasSimsOffCriticalBinaryProfile n G ∨ Higman.HasSimsVariableWedgeLeastCoreProfile n G) ∧
    ¬((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
      Higman.HasSimsOrderedMixedProfile n G ∨ Higman.HasSimsFirstHeightProfile n G ∨ Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨ Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G)) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_orderedMixed_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterOrderedMixedBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  intro n hn
  let A (G : FiniteGrp.{0}) := Higman.HasSimsOffCriticalBinaryProfile n G ∨ Higman.HasSimsVariableWedgeLeastCoreProfile n G
  let B (G : FiniteGrp.{0}) := (Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
    Higman.HasSimsOrderedMixedProfile n G ∨ Higman.HasSimsFirstHeightProfile n G ∨ Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨
    Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G
  let R := fun G => NonabelianMiddleRankFamily n G ∧ ¬ A G ∧ ¬ B G
  let K : Fin 3 → FiniteGrp.{0} → Prop := ![A, B, R]
  have hc : gWith (NonabelianMiddleRankFamily n) (2 ^ n) ≤
      gWith A (2 ^ n) + gWith B (2 ^ n) + gWith R (2 ^ n) := by
    have hs := Higman.gWith_le_sum_of_order_cover K (P := NonabelianMiddleRankFamily n) (n := 2 ^ n) (by
      intro G _ hg
      by_cases ha : A G
      · exact ⟨0, ha⟩
      by_cases hb : B G
      · exact ⟨1, hb⟩
      · exact ⟨2, hg, ha, hb⟩)
    simpa [K, Fin.sum_univ_three, add_assoc] using hs
  have hcut : 257 ≤ n + 1 := (le_max_left 257 M).trans hn
  have ha := Higman.gWith_simsOffCritical_or_variableWedge_le_higman (by omega : 100 ≤ n)
  have hb := Higman.gWith_simsSmallCoreTails_or_family_le_higman (by omega : 16 ≤ n) _
    (Higman.gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman n)
  have hr := h n ((le_max_right 257 M).trans hn)
  calc
    _ ≤ (gWith A (2 ^ n) : ℝ) + gWith B (2 ^ n) + gWith R (2 ^ n) := by exact_mod_cast hc
    _ ≤ _ := (add_le_add (add_le_add ha hb) hr).trans_eq (by push_cast; ring)

/-- The remaining middle ranks after counting the ordinary first-height excess and the binary families. -/
def NonabelianMiddleRankAfterFirstHeightBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
    ¬(Higman.HasSimsOffCriticalBinaryProfile n G ∨ Higman.HasSimsVariableWedgeLeastCoreProfile n G) ∧
    ¬((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
      Higman.HasSimsFirstHeightProfile n G ∨ Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨ Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G)) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_firstHeight_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterFirstHeightBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  apply nonabelianMiddleRankPowerBound_of_orderedMixed_remainder (M := M) (C := C)
  intro n hn
  refine le_trans ?_ (h n hn)
  apply (Nat.cast_le (α := ℝ)).mpr
  apply Higman.gWith_le_of_order_cover
  rintro G _ ⟨hG, hA, hB⟩
  exact ⟨hG, hA, fun h' => hB (h'.imp_right Or.inr)⟩

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_orderedMixed_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_orderedMixed_remainder

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_firstHeight_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_firstHeight_remainder
