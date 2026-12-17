module

public import Erdos1160.HigmanSimsBinaryLeastCore
public import Erdos1160.HigmanSimsDecomposableHeightBudget
public import Erdos1160.HigmanSimsLeastCoreCover
public import Erdos1160.HigmanSimsPrescribedFirstSecond
public import Erdos1160.Hypotheses

import all Erdos1160.HigmanSimsDecomposableNumerics
import all Erdos1160.HigmanSimsShallowLeastCore
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# The effective count with a large least Sims core at arbitrary depth
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem largeCoreBracketExponent_le {m d r s : ℕ}
    (hm : 100 ≤ m) (hd : d ≤ m) (hr : r ≤ m - d)
    (hrank : 5 * (m - d) ≤ 3 * d) (hs : 96 ≤ s) (hq : s - 2 ≤ r) :
    let z := m - d
    let H := z - r
    let q := s - 2
    let D := d.choose 2
    (((r - q) * D + r ^ 2 + 2 * d * q + H * (D - r) + s * r * H + s * (H ^ 2 / 2) : ℕ) : ℝ) ≤
      (2 / 27 : ℝ) * m ^ 3 - 5 * m ^ 2 := by
  intro z H q D
  have hq' : q ≤ r := hq
  have hr' : r ≤ z := hr
  have hz : (d : ℝ) + z = m := by
    dsimp only [z]
    rw [Nat.cast_sub hd]
    ring
  have hH : (r : ℝ) + H = z := by
    dsimp only [H]
    rw [Nat.cast_sub hr']
    ring
  have hqcast : (q : ℝ) = s - 2 := Nat.cast_sub (by omega)
  have hdsq : (D : ℝ) = (d : ℝ) * (d - 1) / 2 := by
    dsimp only [D]
    rw [Nat.cast_choose_two]
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hs' : (96 : ℝ) ≤ s := by exact_mod_cast hs
  have hd' : (d : ℝ) ≤ m := by exact_mod_cast hd
  have hrank' : (5 : ℝ) * z ≤ 3 * d := by exact_mod_cast hrank
  have hrange : (m : ℝ) / 4 ≤ (d : ℝ) - z := by linarith only [hz, hrank']
  have hdiff : (m : ℝ) ^ 2 / 16 ≤ (D : ℝ) - (z : ℝ) ^ 2 / 2 - 2 * d := by
    have hfactor : (d : ℝ) ^ 2 - (z : ℝ) ^ 2 = ((d : ℝ) - z) * m := by
      rw [← hz]
      ring
    have hl := mul_le_mul_of_nonneg_right hrange (by positivity : (0 : ℝ) ≤ m)
    have hlarge := mul_nonneg (sub_nonneg.mpr hm') (by positivity : (0 : ℝ) ≤ m)
    nlinarith only [hdsq, hfactor, hl, hlarge, hd']
  have hbr : (r - q) * D + H * (D - r) ≤ (z - q) * D := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left H (Nat.sub_le D r)) _).trans_eq ?_
    rw [← Nat.add_mul]
    congr 1
    dsimp only [H]
    omega
  have hhalf : (↑(H ^ 2 / 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ 2 / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast Nat.div_mul_le_self (H ^ 2) 2
  have hrh : (r : ℝ) * H + (H : ℝ) ^ 2 / 2 ≤ (z : ℝ) ^ 2 / 2 := by
    rw [← hH]
    nlinarith only [sq_nonneg (r : ℝ)]
  have hcr : (↑((r - q) * D + H * (D - r)) : ℝ) ≤ ((z : ℝ) - q) * D := by
    have hcast := (Nat.cast_le (α := ℝ)).2 hbr
    rw [Nat.cast_mul, Nat.cast_sub (hq'.trans hr')] at hcast
    exact hcast
  have hh : (r : ℝ) * H + (↑(H ^ 2 / 2 : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 / 2 :=
    (add_le_add_right hhalf _).trans hrh
  have hsaving := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ s)
  have hsaving' := mul_le_mul_of_nonneg_right hs' (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / 16)
  have hquadratic : 2 * (D : ℝ) + (r : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have hr'' : (r : ℝ) ≤ z := by exact_mod_cast hr
    have hr2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r) hr'' 2
    rw [← hz]
    nlinarith only [hdsq, hr2, mul_nonneg (by positivity : (0 : ℝ) ≤ d)
      (by positivity : (0 : ℝ) ≤ z), (show (0 : ℝ) ≤ d by positivity)]
  have hcubic : (z : ℝ) * D ≤ (2 / 27 : ℝ) * m ^ 3 := by
    have hnonneg := mul_nonneg (sq_nonneg ((d : ℝ) - 2 * z)) (by positivity : (0 : ℝ) ≤ 4 * d + z)
    have hfactor : ((d : ℝ) - 2 * z) ^ 2 * (4 * d + z) =
        4 * (m : ℝ) ^ 3 - 27 * (d : ℝ) ^ 2 * z := by
      rw [← hz]
      ring
    have hdz := congrArg (fun t : ℝ => (z : ℝ) * t) hdsq
    nlinarith only [hnonneg, hfactor, hdz, mul_nonneg (by positivity : (0 : ℝ) ≤ d)
      (by positivity : (0 : ℝ) ≤ z)]
  have hcont := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ s)
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcr
  have hc' : (2 : ℝ) * d * q ≤ 2 * (d : ℝ) * s := by
    rw [hqcast]
    nlinarith only [show (0 : ℝ) ≤ d by positivity]
  rw [hqcast] at hcr
  nlinarith only [hcr, hcont, hsaving, hsaving', hquadratic, hcubic, hc']

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The binary first two layers of the large-core family. There is no
restriction on the heights or radices of the later layers. -/
structure SimsLargeLeastCoreShape {m d c : ℕ} (P : SimsOuterProfile m d c) : Prop where
  rank : 5 * (m - d) ≤ 3 * d
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  core : 96 ≤ P.coreSize
  gap : P.layout.layerSize 2 + 6 ≤ 2 * (P.coreSize - 1)

/-- An outer profile in the large-core count keeps the size of the
intrinsic least Sims core of the group. -/
def HasSimsLargeLeastCoreProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m + 1)) (c : {j : Fin (m + 1) // 3 ≤ j.val})
    (P : SimsOuterProfile m d.val c.val.val) (_W : P.Witness G) (S : SimsPrescribedFirstSecond G),
    SimsLargeLeastCoreShape P ∧ P.coreSize = S.flag.length

private theorem largeCore_decomposable {m d c : ℕ} {P : SimsOuterProfile m d c}
    {G : Type*} [Group G] [Finite G] {W : P.Witness G} (D : W.BinaryLeadingData)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hgap : P.layout.layerSize 2 + 6 ≤ 2 * (P.coreSize - 1)) :
    P.coreSize - 2 ≤ P.layout.layerSize 2 ∧
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.coreSize - 2) := by
  obtain ⟨_, π₂, _, hπ₂, _⟩ := D.exists_intrinsicProjections S
  let : Module.Finite 𝔽₂ (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hr := LinearMap.finrank_le_finrank_of_surjective hπ₂
  change Module.finrank 𝔽₂ (OrdinaryLeadingSpace G) ≤
    Module.finrank 𝔽₂ (Fin (P.layout.layerSize 2) → 𝔽₂) at hr
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  have hs := S.isFlag.length_le_rank_add_one
  rw [← hcore] at hs
  have hspan : Submodule.span 𝔽₂ {w | ∃ x y, D.pairing x y = w} = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, _, D.pivot i⟩
  have hc := hasSimsDecomposableLeadingSpan_of_leastCore D.pairing
    (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _) D.alternating hspan
    (D.coreSize_le_finrank_of_spanning S hcore) hgap
  rw [← D.firstBinaryTable_eq] at hc
  exact ⟨by omega, hc⟩

/-- All realized large least-core profiles in this rank range fit one
effective Higman allowance, including the choices of rank and outer profile. -/
theorem gWith_simsLargeLeastCoreProfile_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (gWith (HasSimsLargeLeastCoreProfile m) (2 ^ m) : ℝ) ≤ 2 ^ (higmanExponent (m + 1) - m) := by
  classical
  let C := {j : Fin (m + 1) // 3 ≤ j.val}
  let : Fintype C := Fintype.ofFinite _
  let T := (d : Fin (m + 1)) × (c : C) × SimsOuterProfile m d.val c.val.val
  let I := {p : T // ∃ (G : FiniteGrp.{0}) (W : p.2.2.Witness G) (S : SimsPrescribedFirstSecond G),
    Nat.card G = 2 ^ m ∧ SimsLargeLeastCoreShape p.2.2 ∧ p.2.2.coreSize = S.flag.length}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : i.val.2.2.Witness G,
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (i.val.2.2.coreSize - 2)
  let B : ℝ := 2 / 27 * m ^ 3 - 4 * m ^ 2
  have hcount (i : I) : (gWith (F i) (2 ^ m) : ℝ) ≤ 2 ^ B := by
    let d := i.val.1.val
    let c := i.val.2.1.val.val
    let P := i.val.2.2
    let q := P.coreSize - 2
    obtain ⟨G, W, S, hG, hP, hcore⟩ := i.property
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨D⟩ := W.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
    have hq := (largeCore_decomposable D S hcore hP.gap).1
    have hd : d ≤ m := Nat.le_of_lt_succ i.val.1.isLt
    have hr : P.layout.layerSize 2 ≤ m - d := by
      have hr' := first_second_size_le P (i.val.2.1.property.trans' (by decide : 2 ≤ 3))
      omega
    have hB := largeCoreBracketExponent_le (r := P.layout.layerSize 2) (s := P.coreSize)
      hm hd hr hP.rank hP.core hq
    have hb := (Nat.cast_le (α := ℝ)).2
      (W.decomposableBracketExponent_le_height q hP.binaryFirst hP.binarySecond)
    have hp := (Nat.cast_le (α := ℝ)).2 P.powerArrayExponent_le_sq
    have he : (↑(simsPowerArrayExponent P.layout P.radixExponent c + W.decomposableBracketExponent q) : ℝ) ≤ B := by
      rw [Nat.cast_add]
      push_cast only [Nat.cast_pow] at hp
      dsimp only [B]
      linarith only [hB, hb, hp]
    have hn := gWith_simsDecomposableOuterProfile_le P q (W.decomposableBracketExponent q)
      hP.binarySecond (fun _ _ V _ => (V.decomposableBracketExponent_eq W q).le)
    have hcast : (gWith (F i) (2 ^ m) : ℝ) ≤
        (2 : ℝ) ^ (↑(simsPowerArrayExponent P.layout P.radixExponent c + W.decomposableBracketExponent q) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn
    exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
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
  have hcard : Nat.card I ≤ 2 ^ (3 * m ^ 2) := by
    refine ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hcardT).trans ?_
    have hchoice : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    refine (Nat.mul_le_mul hchoice (Nat.mul_le_mul_right _ hchoice)).trans ?_
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hlin := Nat.mul_le_mul_right m (by omega : 7 ≤ m)
    rw [← pow_two] at hlin
    omega
  have hcast : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ (3 * (m : ℝ) ^ 2) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h
    push_cast at h
    exact h
  have hsum : gWith (HasSimsLargeLeastCoreProfile m) (2 ^ m) ≤ ∑ i, gWith (F i) (2 ^ m) := by
    apply gWith_le_sum_of_order_cover
    rintro G hG ⟨d, c, P, W, S, hP, hcore⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨D⟩ := W.nonempty_binaryLeadingData hP.binaryFirst hP.binarySecond
    exact ⟨⟨⟨d, c, P⟩, G, W, S, hG, hP, hcore⟩, W, (largeCore_decomposable D S hcore hP.gap).2⟩
  calc
    _ ≤ ∑ i, (gWith (F i) (2 ^ m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2 : ℝ) ^ B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Nat.card I : ℝ) * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2 : ℝ) ^ (3 * (m : ℝ) ^ 2) * 2 ^ B := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold higmanExponent
      dsimp only [B]
      push_cast
      have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (by positivity : (0 : ℝ) ≤ m), hm']

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsLargeLeastCoreProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsLargeLeastCoreProfile_le_higman
