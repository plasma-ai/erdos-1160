module

public import Erdos1160.HigmanSimsOffCriticalBinary
import all Erdos1160.HigmanSimsVariableWedgeLeastCore
import all Erdos1160.HigmanSimsLargeLeastCore

/-!
# Pool the cubic-deficit and variable-wedge families over the same profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

private def offCriticalOrWedge (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  ∃ _W : P.Witness G, SimsOffCriticalBinaryShape P ∨
    ∃ S : SimsPrescribedFirstSecond G, SimsVariableWedgeLeastCoreShape P ∧ P.coreSize = S.flag.length

private theorem variableWedge_fixed_profile {R : FiniteGrp.{0}} [Group.IsNilpotent R]
    (W : P.Witness R) (S : SimsPrescribedFirstSecond R) (hP : SimsVariableWedgeLeastCoreShape P)
    (hcore : P.coreSize = S.flag.length) (hm : 100 ≤ m) (hd : d ≤ m) (hc : 3 ≤ c)
    (ho : ¬ SimsOffCriticalBinaryShape P) :
    (gWith (offCriticalOrWedge P) (2 ^ m) : ℝ) ≤
      (2 : ℝ) ^ ((2 / 27 : ℝ) * m ^ 3 - (5 / 2) * m ^ 2) := by
  let q := P.coreSize - 2
  obtain ⟨l, hgap, hcode⟩ := exists_simsWedgeCount_of_triangular_gap
    (by have := hP.core; omega : 2 ≤ P.coreSize - 1) hP.gap
  let F (G : FiniteGrp.{0}) := ∃ V : P.Witness G,
    HasSimsVariableWedgeLeadingSpan V.chart.firstBinaryTable q l
  have hn : gWith (offCriticalOrWedge P) (2 ^ m) ≤ gWith F (2 ^ m) := by
    apply gWith_le_of_order_cover
    rintro G hG ⟨V, h⟩
    obtain ⟨T, _, he⟩ := h.resolve_left ho
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨D⟩ := V.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
    exact ⟨V, (leastCore_variableWedge D T he l (by have := hP.core; omega) hgap).2⟩
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
  have hq := (leastCore_variableWedge D S hcore l (by have := hP.core; omega) hgap).1
  change q ≤ P.layout.layerSize 2 at hq
  have hr : P.layout.layerSize 2 ≤ m - d := by
    have h := first_second_size_le P (by omega : 2 ≤ c)
    omega
  have hB := largeCoreBracketExponent_le (r := P.layout.layerSize 2) (s := P.coreSize)
    hm hd hr hP.rank hP.core hq
  have hb := (Nat.cast_le (α := ℝ)).2
    (W.decomposableBracketExponent_le_height q hP.binaryFirst hP.binarySecond)
  have hp := (Nat.cast_le (α := ℝ)).2 P.powerArrayExponent_le_sq
  have hcost := simsWedgeCount_overhead_le (s := P.coreSize) (by omega : d + P.layout.layerSize 2 ≤ m) hcode
  change 2 * l * d * q ≤ m ^ 2 + 16 * m at hcost
  have hcostR : 2 * (l : ℝ) * d * q ≤ (m : ℝ) ^ 2 + 16 * m := by exact_mod_cast hcost
  have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hmargin : (↑(simsPowerArrayExponent P.layout P.radixExponent c +
      (W.decomposableBracketExponent q + 2 * l * d * q)) : ℝ) ≤
      (2 / 27 : ℝ) * m ^ 3 - (5 / 2) * m ^ 2 := by
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    push_cast only [Nat.cast_pow] at hp
    nlinarith only [hB, hb, hp, hcostR,
      mul_nonneg (sub_nonneg.mpr hmR) (Nat.cast_nonneg (α := ℝ) m)]
  have hN := hn.trans (gWith_simsVariableWedgeOuterProfile_le W q l hP.binarySecond)
  have hR := (Nat.cast_le (α := ℝ)).mpr hN
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hR
  exact hR.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmargin)

private theorem offCriticalOrWedge_fixed_profile {R : FiniteGrp.{0}} [Group.IsNilpotent R]
    (W : P.Witness R) (hW : SimsOffCriticalBinaryShape P ∨
      ∃ S : SimsPrescribedFirstSecond R, SimsVariableWedgeLeastCoreShape P ∧ P.coreSize = S.flag.length)
    (hm : 100 ≤ m) (hd : d ≤ m) (hc : 3 ≤ c) :
    (gWith (offCriticalOrWedge P) (2 ^ m) : ℝ) ≤
      (2 : ℝ) ^ ((2 / 27 : ℝ) * m ^ 3 - (5 / 2) * m ^ 2) := by
  by_cases hO : SimsOffCriticalBinaryShape P
  · have hcover := gWith_le_of_order_cover (P := offCriticalOrWedge P) (Q := fun G => Nonempty (P.Witness G))
      (n := 2 ^ m) (by rintro G _ ⟨V, _⟩; exact ⟨V⟩)
    have h := (Nat.cast_le (α := ℝ)).mpr (hcover.trans (gWith_simsOuterProfile_le P (by omega)))
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hO.exponent_le W hc hd))
  · obtain ⟨S, hP, hs⟩ := hW.resolve_left hO
    exact variableWedge_fixed_profile W S hP hs hm hd hc hO

/-- A single profile sum pays for both rank ranges, including overlaps. -/
theorem gWith_simsOffCritical_or_variableWedge_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (gWith (fun G => HasSimsOffCriticalBinaryProfile m G ∨ HasSimsVariableWedgeLeastCoreProfile m G)
      (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let C := {j : Fin (m + 1) // 3 ≤ j.val}
  let : Fintype C := Fintype.ofFinite _
  let T := (d : Fin (m + 1)) × (c : C) × SimsOuterProfile m d.val c.val.val
  let I := {p : T // ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ offCriticalOrWedge p.2.2 G}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) := offCriticalOrWedge i.val.2.2
  let B : ℝ := (2 / 27 : ℝ) * m ^ 3 - (5 / 2) * m ^ 2
  have hcount (i : I) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ B := by
    obtain ⟨G, hG, W, hW⟩ := i.property
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    exact offCriticalOrWedge_fixed_profile W hW hm (Nat.le_of_lt_succ i.val.1.isLt) i.val.2.1.property
  have hC : Nat.card C ≤ m + 1 := by
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin (m + 1))
  have hcardT : Nat.card T ≤ (m + 1) * ((m + 1) * 2 ^ (2 * m ^ 2 + 5 * m)) := by
    dsimp only [T]
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _d : Fin (m + 1), (m + 1) * 2 ^ (2 * m ^ 2 + 5 * m) := by
        apply Finset.sum_le_sum
        intro d _
        rw [Nat.card_sigma]
        calc
          _ ≤ ∑ _c : C, 2 ^ (2 * m ^ 2 + 5 * m) := by
            apply Finset.sum_le_sum
            intro c _
            exact card_simsOuterProfile_le_quad_of_cutoff c.property
              (Nat.le_of_lt_succ c.val.isLt) (Nat.le_of_lt_succ d.isLt)
          _ = Nat.card C * 2 ^ (2 * m ^ 2 + 5 * m) := by simp [Nat.card_eq_fintype_card]
          _ ≤ _ := Nat.mul_le_mul_right _ hC
      _ = _ := by simp
  have hcard : Nat.card I ≤ 2 ^ (2 * m ^ 2 + 7 * m) := by
    refine ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hcardT).trans ?_
    have hchoice : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    refine (Nat.mul_le_mul hchoice (Nat.mul_le_mul_right _ hchoice)).trans_eq ?_
    simp only [← pow_add]
    congr 1
    ring
  have hcast : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ) ^ 2 + 7 * m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h
    push_cast at h
    exact h
  have hsum : gWith (fun G => HasSimsOffCriticalBinaryProfile m G ∨ HasSimsVariableWedgeLeastCoreProfile m G)
      (2 ^ m) ≤ ∑ i, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG (⟨d, c, P, ⟨W⟩, hP⟩ | ⟨d, c, P, W, S, hP, hcore⟩)
    · have h : offCriticalOrWedge P G := ⟨W, Or.inl hP⟩
      exact ⟨⟨⟨d, c, P⟩, G, hG, h⟩, h⟩
    · have h : offCriticalOrWedge P G := ⟨W, Or.inr ⟨S, hP, hcore⟩⟩
      exact ⟨⟨⟨d, c, P⟩, G, hG, h⟩, h⟩
  calc
    _ ≤ ∑ i, (gWith (F i) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2 : ℝ) ^ B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Nat.card I : ℝ) * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2 : ℝ) ^ (2 * (m : ℝ) ^ 2 + 7 * m) * 2 ^ B := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp only [B]
      unfold higmanExponent
      push_cast
      have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hmR) (Nat.cast_nonneg (α := ℝ) m), hmR]

end Erdos1160.Higman

namespace Erdos1160

/-- The middle-rank complement after counting binary profiles by rank deficit, least core, breadth or mixed action. -/
def NonabelianMiddleRankAfterOffCriticalBinaryBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
    ¬(Higman.HasSimsOffCriticalBinaryProfile n G ∨ Higman.HasSimsVariableWedgeLeastCoreProfile n G) ∧
    ¬((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
      Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨ Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G)) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_offCriticalBinary_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterOffCriticalBinaryBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  intro n hn
  let A (G : FiniteGrp.{0}) := Higman.HasSimsOffCriticalBinaryProfile n G ∨ Higman.HasSimsVariableWedgeLeastCoreProfile n G
  let B (G : FiniteGrp.{0}) := (Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
    Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨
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
    (Higman.gWith_simsRawPairs_or_mixedDepth_le_higman n)
  have hr := h n ((le_max_right 257 M).trans hn)
  calc
    _ ≤ (gWith A (2 ^ n) : ℝ) + gWith B (2 ^ n) + gWith R (2 ^ n) := by exact_mod_cast hc
    _ ≤ _ := (add_le_add (add_le_add ha hb) hr).trans_eq (by push_cast; ring)

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_offCriticalBinary_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_offCriticalBinary_remainder
