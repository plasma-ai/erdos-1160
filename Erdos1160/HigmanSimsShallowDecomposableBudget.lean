module

public import Erdos1160.HigmanSimsShallowJacobiChart
public import Erdos1160.HigmanSimsDecomposableUnion
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-!
# Counting shallow profiles with many independent decomposable first-table forms
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {k : ℕ} {P : SimsOuterProfile (3 * k) (2 * k) 5}

namespace SimsShallowJacobiShape

/-- Fixing only the first table leaves one full mixed fan at leading weight. -/
theorem leadingTail (S : SimsShallowJacobiShape P) :
    P.sites.leadingTailCost P.radixExponent = Nat.card P.sites.Mixed + 2 * P.coreSize := by
  change P.height 3 * _ + P.sites.higherLeadingCost P.radixExponent = _
  rw [S.three, one_mul, P.sites.card_mixed, S.higherLeading]

/-- Half as many free first-table forms leave at most one cubic term.
The bound applies at every core size. -/
theorem decomposableBracket_le (S : SimsShallowJacobiShape P) {G : Type} [Group G] [Finite G]
    [Group.IsNilpotent G] (W : P.Witness G) :
    W.decomposableBracketExponent (k / 2) ≤ k ^ 3 + 17 * k ^ 2 + 6 * k := by
  have hs : P.coreSize ≤ 2 * k := Nat.le_of_lt_succ P.2.2.1.isLt
  have hr : k - 3 ≤ k := Nat.sub_le _ _
  have hF : Nat.card P.sites.Mixed ≤ 2 * k ^ 2 := by
    rw [P.sites.card_mixed]
    refine (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin, S.second]
    exact (Nat.mul_le_mul hr hs).trans_eq (by ring)
  have hD : (2 * k).choose 2 ≤ 2 * k ^ 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left (2 * k) (Nat.sub_le (2 * k) 1)
    calc
      _ ≤ (2 * k * (2 * k)) / 2 := Nat.div_le_div_right h
      _ = _ := by rw [show 2 * k * (2 * k) = (2 * k ^ 2) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  have hfree : (k - 3 - k / 2) * (2 * k).choose 2 ≤ k ^ 3 := by
    calc
      _ ≤ (k - 3 - k / 2) * (2 * k ^ 2) := Nat.mul_le_mul_left _ hD
      _ = (2 * (k - 3 - k / 2)) * k ^ 2 := by ring
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hrows := Nat.pow_le_pow_left hr 2
  have hvec : 2 * (2 * k) * (k / 2) ≤ 4 * k ^ 2 :=
    (Nat.mul_le_mul_left _ (Nat.div_le_self k 2)).trans_eq (by ring)
  have he := S.excess W
  have hsub := Nat.sub_le ((2 * k).choose 2) (k - 3)
  unfold SimsOuterProfile.Witness.decomposableBracketExponent
  dsimp only
  rw [P.2.1.property, S.second, S.leadingTail]
  omega

/-- Groups with this one outer profile fit the power and bracket budget. -/
theorem gWith_halfDecomposable_le (S : SimsShallowJacobiShape P) (hk : 3 ≤ k) :
    gWith (fun G => ∃ W : P.Witness G, HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (k / 2))
      (2 ^ (3 * k)) ≤ 2 ^ (k ^ 3 + 19 * k ^ 2 + 9 * k + 3) := by
  refine (gWith_simsDecomposableOuterProfile_le P (k / 2) (k ^ 3 + 17 * k ^ 2 + 6 * k)
    S.binarySecond (fun G hG W _ => ?_)).trans (Nat.pow_le_pow_right (by decide) ?_)
  · let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    exact S.decomposableBracket_le W
  · rw [S.power hk, show 2 * k * k = 2 * k ^ 2 by ring]
    omega

end SimsShallowJacobiShape

/-- A shallow profile of this group admits at least half as many independent
decomposable forms as the parameter k, rounded down. -/
def HasSimsShallowHalfDecomposable (k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : SimsOuterProfile (3 * k) (2 * k) 5) (_ : SimsShallowJacobiShape P) (W : P.Witness G),
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (k / 2)

/-- The full outer-profile union retains half a cubic term of Higman allowance. -/
theorem gWith_simsShallowHalfDecomposable_le_higman {k : ℕ} (hk : 512 ≤ k) :
    (gWith (HasSimsShallowHalfDecomposable k) (2 ^ (3 * k)) : ℝ) ≤
      2 ^ (higmanExponent (3 * k + 1) - 3 * k - (k : ℝ) ^ 3 / 2) := by
  classical
  let I := {P : SimsOuterProfile (3 * k) (2 * k) 5 // SimsShallowJacobiShape P}
  let : Fintype I := Fintype.ofFinite _
  let F (p : I) (G : FiniteGrp.{0}) := ∃ W : p.val.Witness G,
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (k / 2)
  let B := k ^ 3 + 19 * k ^ 2 + 9 * k + 3
  have hcard : Nat.card I ≤ 2 ^ shallowJacobiOuterBits k :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
      ((card_simsOuterProfile_le (by omega : 0 < 3 * k) (by decide : 3 ≤ 5)).trans
        (shallowJacobi_outer_factor_le (by omega)))
  have hcount : gWith (HasSimsShallowHalfDecomposable k) (2 ^ (3 * k)) ≤
      2 ^ (shallowJacobiOuterBits k + B) := calc
    _ ≤ ∑ p : I, gWith (F p) (2 ^ (3 * k)) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨P, S, W, hW⟩
      exact ⟨⟨P, S⟩, W, hW⟩
    _ ≤ ∑ _p : I, 2 ^ B :=
      Finset.sum_le_sum fun p _ => p.property.gWith_halfDecomposable_le (by omega)
    _ = Nat.card I * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by rw [pow_add 2 (shallowJacobiOuterBits k) B]; exact Nat.mul_le_mul_right _ hcard
  have hlog (n : ℕ) : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have houter : shallowJacobiOuterBits k ≤ 12 * k ^ 2 + 11 * k + 5 := by
    unfold shallowJacobiOuterBits
    have hm := Nat.mul_le_mul_left (4 * k) (hlog (3 * k))
    rw [show 4 * k * (3 * k) = 12 * k ^ 2 by ring] at hm
    have hd := hlog (2 * k + 1)
    omega
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcount
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hcast
  apply hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hout := (Nat.cast_le (α := ℝ)).mpr houter
  dsimp only [B, higmanExponent]
  push_cast at hout ⊢
  have hk' : (512 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 := mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ) by positivity)
  have hk3 := mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (k : ℝ))
  nlinarith only [hout, hk', hk2, hk3]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsShallowHalfDecomposable_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsShallowHalfDecomposable_le_higman
