module

public import Erdos1160.HigmanSimsCommonFirstDepth
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Pool common-first continuations and terminal projections
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The cutoff can be chosen up to the group order exponent, as in the other
outer-profile counts. -/
def HasSimsCommonFirstDepth (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d c : ℕ) (P : SimsOuterProfile m d c) (W : P.Witness G), c ≤ m ∧ SimsCommonFirstDepthWindow P ∧ W.HasCommonFirstFactor

/-- An intrinsic least core of any size is covered in the displayed depth range
when the bracket has a common first factor. -/
theorem commonFirstDepth_or_largeLeastCore {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hW : W.HasCommonFirstFactor) (B : SimsPrescribedFirstSecond G) (hcore : P.coreSize = B.flag.length)
    (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (ht : 2 ≤ P.layout.layerSize 3) (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hu : m-d-P.layout.layerSize 2-P.layout.layerSize 3+4 ≤ 3*P.layout.layerSize 3) :
    HasSimsCommonFirstDepth m G ∨ HasSimsLargeLeastCoreProfile m G := by
  by_cases hs : 2*P.coreSize ≤ m-d+8
  · exact Or.inl ⟨d, c, P, W, hcm, simsCommonFirstDepthWindow_of_smallCore W hc h₁ h₂ ht hz hlo hhi hs hu, hW⟩
  · have hr := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
    have hlarge : SimsLargeLeastCoreShape P := ⟨by omega, h₁, h₂, by omega, by omega⟩
    exact Or.inr ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, B, hlarge, hcore⟩

private def terminalAtCutoff (P : SimsOuterProfile m d c) : Prop :=
  ∃ h : c = 3, SimsTerminalProjectionWindow (h ▸ P)

private def branch (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  ∃ W : P.Witness G, terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P ∧ W.HasCommonFirstFactor

private theorem branch_count
    (h : terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P) :
    (gWith (branch P) (2^m) : ℝ) ≤ ((m : ℝ)+1)^3 * 2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  by_cases ht : terminalAtCutoff P
  · obtain ⟨rfl, S⟩ := ht
    exact ((Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover (P := branch P) (Q := fun G => Nonempty (P.Witness G))
      (n := 2^m) (by rintro G _ ⟨W, _⟩; exact ⟨W⟩))).trans S.gWith_le
  · have hcount := (h.resolve_left ht).gWith_le
    have hsub := gWith_le_of_order_cover (P := branch P) (Q := fun G => ∃ W : P.Witness G, W.HasCommonFirstFactor)
      (n := 2^m) (by rintro G _ ⟨W, hW⟩; exact ⟨W, ((hW.resolve_left ht).2)⟩)
    refine ((Nat.cast_le (α := ℝ)).mpr hsub).trans (hcount.trans ?_)
    apply le_mul_of_one_le_left (by positivity)
    exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) m])

private theorem card_depthProfiles_mul_choices_le {m d c z : ℕ} (hm : m = d + z)
    (hz : 1024 ≤ z) (hd : 10 * d ≤ 21 * z) (hc : 3 ≤ c) (hcm : c ≤ m) :
    (m + 1) ^ 5 * Nat.card (SimsOuterProfile m d c) ≤ 2 ^ (z ^ 2 / 3) := by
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
  have hprof := card_simsOuterProfile_le (d := d) (by omega : 0 < m) hc
  have hj : 32 * j ≤ z := by dsimp [j]; omega
  have hbits : j * 5 + (m - 1 + (m + c + (j + (j * (5 * z) + m)))) ≤ z ^ 2 / 3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have hm4 : m ≤ 4 * z := by omega
    have hsub := Nat.sub_le m 1
    have hsq := Nat.mul_le_mul_right z hj
    have hbase := Nat.mul_le_mul_right z hz
    nlinarith only [hj, hm4, hsub, hsq, hbase, hcm, hz]
  calc
    _ ≤ (2 ^ j) ^ 5 * (2 ^ (m - 1) * (2 ^ (m + c) * (2 ^ j * (2 ^ (j * (5 * z)) * 2 ^ m)))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm' _) (hprof.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd' (Nat.mul_le_mul_right _ hsites)))))
    _ = 2 ^ (j * 5 + (m - 1 + (m + c + (j + (j * (5 * z) + m))))) := by
      rw [← pow_mul]
      simp only [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

/-- One metadata and generating-rank sum covers all common-first depths and the
previous terminal projection family. -/
theorem gWith_simsTerminal_or_commonFirstDepth_le_higman (m : ℕ) :
    (gWith (fun G => HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G) (2^m) : ℝ) ≤
      2^(higmanExponent (m+1)-m-m) := by
  classical
  let B := higmanExponent (m+1)-m-m
  let M := m+1
  let K := {k : Fin (m+1) × Fin (m+1) // 1024 ≤ m-k.1.val ∧ 10*k.1.val ≤ 21*(m-k.1.val) ∧ 3 ≤ k.2.val}
  let : Fintype K := Fintype.ofFinite _
  let S (k : K) (G : FiniteGrp.{0}) := ∃ P : SimsOuterProfile m k.val.1.val k.val.2.val, branch P G
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have hK (k : K) : (gWith (S k) (2^m) : ℝ) ≤ 2^B/(M : ℝ)^2 := by
    let d := k.val.1.val
    let c := k.val.2.val
    let z := m-d
    let C := (z : ℝ)^2/3
    let I := {P : SimsOuterProfile m d c // terminalAtCutoff P ∨ SimsCommonFirstDepthWindow P}
    let : Fintype I := Fintype.ofFinite _
    have hsum : gWith (S k) (2^m) ≤ ∑ i : I, gWith (branch i.val) (2^m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨P, W, h⟩
      exact ⟨⟨P, h.imp_right And.left⟩, W, h⟩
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
    have hcount (i : I) : (gWith (branch i.val) (2^m) : ℝ) ≤ (M : ℝ)^3 * 2^(B-C) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using branch_count i.property
    apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    calc
      _ ≤ (∑ i : I, (gWith (branch i.val) (2^m) : ℝ)) * (M : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (sq_nonneg _)
      _ ≤ (∑ _ : I, (M : ℝ)^3*(2:ℝ)^(B-C))*(M:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hcount i) (sq_nonneg _)
      _ = ((M : ℝ)^5 * Nat.card I)*2^(B-C) := by simp [Nat.card_eq_fintype_card]; ring
      _ ≤ 2^C*2^(B-C) := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
  have hcover : gWith (fun G => HasSimsTerminalProjectionWindow m G ∨ HasSimsCommonFirstDepth m G) (2^m) ≤
      ∑ k : K, gWith (S k) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG (⟨d, P, ⟨W⟩, hP⟩ | ⟨d, c, P, W, hc, hP, hW⟩)
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨3, by omega⟩), hz, hP.upper, le_rfl⟩, P, W, Or.inl ⟨rfl, hP⟩⟩
    · have hz := hP.heightBound
      exact ⟨⟨(⟨d, by omega⟩, ⟨c, by omega⟩), hz, hP.upper, hP.cutoff⟩, P, W, Or.inr ⟨hP, hW⟩⟩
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

/-- The middle-rank complement additionally excludes the realized common-first continuations. -/
def NonabelianMiddleRankAfterCommonFirstDepthBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
    ¬Higman.HasSimsLargeLeastCoreProfile n G ∧
    ¬((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
      Higman.HasSimsTerminalProjectionWindow n G ∨ Higman.HasSimsCommonFirstDepth n G)) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_commonFirstDepth_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterCommonFirstDepthBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) :=
  nonabelianMiddleRankPowerBound_of_counted_family _ (fun n hn =>
    Higman.gWith_simsSmallCoreTails_or_family_le_higman hn _ (Higman.gWith_simsTerminal_or_commonFirstDepth_le_higman n)) h

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_commonFirstDepth_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_commonFirstDepth_remainder
