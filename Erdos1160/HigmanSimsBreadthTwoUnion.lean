module

public import Erdos1160.HigmanSimsBreadthTwoCover
import Erdos1160.HigmanSimsUnitTailJacobi

/-!
# Sum the near-critical cutoff-four profiles over the generating rank
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The third-height-one profiles with fourth height at least three use
one linear saving after summing every cutoff-four profile and rank. -/
theorem gWith_simsFourthHeightAtFour_le_higman (m : ℕ) :
    (gWith (HasSimsFourthHeightAtFour m) (2^m) : ℝ) ≤ 2^(higmanExponent (m+1)-m-m) := by
  classical
  let D := {d : Fin (m+1) // 1024 ≤ m-d.val ∧ 10*d.val ≤ 21*(m-d.val)}
  let : Fintype D := Fintype.ofFinite _
  let F (i : D) (G : FiniteGrp.{0}) := ∃ P : SimsOuterProfile m i.val.val 4,
    Nonempty (P.Witness G) ∧ SimsPaidFourthHeightAtFour P
  let B := higmanExponent (m+1)-m-m
  have hM : (0 : ℝ) < m+1 := by positivity
  have hrank (i : D) : (gWith (F i) (2^m) : ℝ) ≤ 2^B/(m+1) := by
    let d := i.val.val
    let z := m-d
    let C := (z : ℝ)^2/3
    let I := {P : SimsOuterProfile m d 4 // SimsPaidFourthHeightAtFour P}
    let : Fintype I := Fintype.ofFinite _
    let K (j : I) (G : FiniteGrp.{0}) := Nonempty (j.val.Witness G)
    have hd : d ≤ m := Nat.le_of_lt_succ i.val.isLt
    have hcard : Nat.card I ≤ Nat.card (SimsOuterProfile m d 4) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have hp : (m+1)^2 ≤ (m+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hbits := (Nat.mul_le_mul hp hcard).trans (card_simsUnitTailProfiles_mul_choices_le
      (show m=d+z by dsimp [z]; omega) i.property.1 i.property.2 (by decide : 2 ≤ 2) (by dsimp [z,d]; have := i.property.1; omega))
    have hcast : ((m : ℝ)+1)^2*Nat.card I ≤ (2 : ℝ)^C := by
      have h : ((m : ℝ)+1)^2*Nat.card I ≤ (2 : ℝ)^(z^2/3) := by exact_mod_cast hbits
      rw [← Real.rpow_natCast (2 : ℝ) (z^2/3)] at h
      apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      apply (le_div_iff₀ (by norm_num : (0 : ℝ)<3)).mpr
      exact_mod_cast Nat.div_mul_le_self (z^2) 3
    have hsum : gWith (F i) (2^m) ≤ ∑ j : I, gWith (K j) (2^m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨P, W, S⟩
      exact ⟨⟨P,S⟩,W⟩
    have hcount (j : I) : (gWith (K j) (2^m) : ℝ) ≤ (m+1 : ℝ)*2^(B-C) := j.property.gWith_le
    apply (le_div_iff₀ hM).mpr
    calc
      _ ≤ (∑ j : I, (gWith (K j) (2^m) : ℝ))*(m+1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hM.le
      _ ≤ (∑ _ : I, (m+1 : ℝ)*(2 : ℝ)^(B-C))*(m+1) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => hcount j) hM.le
      _ = (((m : ℝ)+1)^2*Nat.card I)*2^(B-C) := by simp [Nat.card_eq_fintype_card]; ring
      _ ≤ 2^C*2^(B-C) := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
  have hcover : gWith (HasSimsFourthHeightAtFour m) (2^m) ≤ ∑ i : D, gWith (F i) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨d, P, W, S⟩
    have hz := S.heightBound
    exact ⟨⟨⟨d, by omega⟩,hz,S.upper⟩,P,W,S⟩
  have hD : Nat.card D ≤ m+1 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (Nat.card_fin _)
  calc
    _ ≤ ∑ i : D, (gWith (F i) (2^m) : ℝ) := by exact_mod_cast hcover
    _ ≤ ∑ _ : D, ((2 : ℝ)^B/(m+1)) := Finset.sum_le_sum fun i _ => hrank i
    _ = (Nat.card D : ℝ)*(2^B/(m+1)) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ((m : ℝ)+1)*(2^B/(m+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
    _ = _ := by field_simp [hM.ne']; rfl

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsFourthHeightAtFour_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsFourthHeightAtFour_le_higman
