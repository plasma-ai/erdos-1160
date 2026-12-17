module

public import Erdos1160.HigmanSimsSingleExcessHighBreadth

/-!
# Excluding one extra bit in the abelianization from the eventual remainder
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

private theorem rank_band_of_singleExcess_window {d z : ℕ} (hz : 1000000000000 ≤ z)
    (h : ((d:ℝ)-2*z)^4 < 2304*(z:ℝ)^3) : 199*z ≤ 100*d ∧ 100*d ≤ 201*z := by
  have hzR : (1000000000000:ℝ) ≤ z := by exact_mod_cast hz
  have hcap : 2304*(z:ℝ)^3 ≤ ((z:ℝ)/100)^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzR) (pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 3),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 3]
  have hdist : |(d:ℝ)-2*z| < (z:ℝ)/100 := by
    by_contra! hc
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (z:ℝ)/100) hc 4
    rw [Even.pow_abs (by decide : Even 4)] at hs
    linarith only [h,hcap,hs]
  obtain ⟨ha,hb⟩ := abs_lt.mp hdist
  exact ⟨by exact_mod_cast (show 199*(z:ℝ) ≤ 100*d by linarith only [ha]),
    by exact_mod_cast (show 100*(d:ℝ) ≤ 201*z by linarith only [hb])⟩

/-- A surviving group has abelianization order strictly greater than twice
the minimum allowed by its generating rank. -/
theorem FrattiniMiddleRankRemainder.lt_card_abelianization_twice {m : ℕ} {G : FiniteGrp.{0}}
    (h : FrattiniMiddleRankRemainder m G) (hG : Nat.card G=2^m) (hm : 6000000000000 ≤ m) :
    2^(Group.rank G+1) < Nat.card (Abelianization G) := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,he,_,_⟩ := C.exists_outerProfile hG rfl (C.weight_le_of_card hG)
  have hmid := h.1.1.1.2.1
  have hz : 1000000000000 ≤ z := by dsimp [z,d]; omega
  have hc : 3 ≤ m := by omega
  have hd : d≤m := by dsimp only [z] at hz; omega
  have hpos := h.1.lt_card_abelianization hG (by omega)
  rw [W.card_abelianization] at hpos ⊢
  have h₀ : d < P.height 1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hpos
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  change d+1 < P.height 1
  by_contra! hex
  have hheight : P.height 1=d+1 := by omega
  have hA : Nat.card (Abelianization G)=2^(d+1) := W.card_abelianization.trans (congrArg (2^·) hheight)
  have hx : P.firstExcess=1 := by change P.height 1-d=1; omega
  have hwin := (h.singleExcess_rank_window hG (by omega) hA).2
  obtain ⟨hlo,hhi⟩ := rank_band_of_singleExcess_window hz hwin
  have htri := (h.singleExcess_rank_core W S he hG rfl hc le_rfl (by omega) hA).2
  have hb := h.singleExcess_breadth_gt W S he hG rfl hc le_rfl hx hz hlo (by omega)
  have hraw := W.singleExcess_exponent_le_of_highBreadth hG rfl hx hc hz hlo hhi htri (by omega)
  exact h.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inl hraw⟩

/-- Only abelianizations with at least two extra bits remain in the eventual
middle-rank count. -/
theorem nonabelianMiddleRankPowerBound_of_two_first_excess_remainder {M C : ℕ}
    (h : ∀ n, M ≤ n+1 → (gWith (fun G => FrattiniMiddleRankRemainder n G ∧
      2^(Group.rank G+1)<Nat.card (Abelianization G)) (2^n) : ℝ) ≤
        C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound (max 6000000000001 M) (C+2) := by
  rw [← show max 60000000001 (max 6000000000001 M)=max 6000000000001 M by omega]
  apply nonabelianMiddleRankPowerBound_of_frattini_remainder
  intro n hn
  refine le_trans ?_ (h n (by omega))
  apply (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover ?_)
  rintro G hG ⟨hR,_⟩
  exact ⟨hR,hR.lt_card_abelianization_twice hG (by omega)⟩

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_two_first_excess_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_two_first_excess_remainder
