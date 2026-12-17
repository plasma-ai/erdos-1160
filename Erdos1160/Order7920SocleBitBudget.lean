module

public import Erdos1160.EventualSixFactorHighRoot
import Mathlib.Tactic

@[expose] public section

namespace Erdos1160

/-- All outer generator tuples are charged at the ambient dyadic height. -/
def order7920SocleBits (k m : ℕ) := 83*k+(104*k+k^2)*m

theorem order7920SocleBits_light {k m : ℕ} (hm : 100000 ≤ m) (hk : 12*k ≤ m) :
    order7920SocleBits k m ≤ eventualLightSocleBits m := by
  let c := order7920SocleBits k m
  have h₁ : 144*c ≤ m^3+1248*m^2+996*m := by
    dsimp [c,order7920SocleBits]
    nlinarith only [Nat.mul_le_mul_right m (Nat.pow_le_pow_left hk 2),Nat.mul_le_mul_right m hk,hk]
  have h₂ : 135*(c+6)+(240*m^2+240*m+1080) ≤ m^3 := by
    nlinarith only [h₁,Nat.mul_le_mul_right (m^2) hm,Nat.mul_le_mul_right m hm,hm]
  have h₃ : c+6 ≤ (m^3-(240*m^2+240*m+1080))/135 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  change c ≤ (m^3-(240*m^2+240*m+1080))/135-2+m/4-4
  omega

theorem order7920SocleBits_high {k m a : ℕ} (hm : 100000 ≤ m) (ha : a < m)
    (hheavy : 5*m < 7*a) (hk : 8*k ≤ m-(a+1)) :
    order7920SocleBits k m ≤ highSocleExcessBits a m := by
  let t := m-(a+1)
  let x := 2*a-5*t
  have ht : m = a+1+t := by dsimp [t]; omega
  have htop : 5*t ≤ 2*a := by omega
  have hx : x+7*t+2 = 2*m := by dsimp [x]; omega
  change 8*k ≤ t at hk
  have hk' : 24*k ≤ m := by omega
  let c := order7920SocleBits k m
  have h₁ : 192*c ≤ m^2*t+2496*m*t+1992*t := by
    dsimp [c,order7920SocleBits]
    nlinarith only [Nat.mul_le_mul_right m (Nat.mul_le_mul hk' hk),Nat.mul_le_mul_right m hk,hk]
  have h₂ : 180*c ≤ m^2*t := by
    nlinarith only [h₁,Nat.mul_le_mul_right (m*t) hm,Nat.mul_le_mul_right t hm]
  have h₃ : m^2 ≤ x^2+60*t^2 := by
    zify at hm hx ⊢
    have he : ((x : ℤ)+7*t)^2=(2*(m : ℤ)-2)^2 := congrArg (·^2) (by linarith only [hx])
    nlinarith only [he,sq_nonneg ((x : ℤ)-7*t),sq_nonneg ((m : ℤ)-4),hm]
  change c ≤ (60*t^3+x^2*t)/180
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  nlinarith only [h₂,Nat.mul_le_mul_right t h₃]

end Erdos1160
