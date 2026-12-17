module

public import Erdos1160.EventualSixFactorHighRoot
import Mathlib.Tactic

@[expose] public section

namespace Erdos1160

def movingSocleFactorBits (m : ℕ) := m/10000

def movingSocleTupleBits (k m : ℕ) := (2*m+1)*k*movingSocleFactorBits m

theorem height_le_two_pow_movingSocleFactorBits {m : ℕ} (hm : 1000000 ≤ m) : m ≤ 2^(movingSocleFactorBits m) := by
  have h (x : ℕ) (hx : 32 ≤ x) : 10000*(x+1) ≤ 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x _ ih => rw [pow_succ]; omega
  have hl : 32 ≤ movingSocleFactorBits m := by dsimp [movingSocleFactorBits]; omega
  exact (show m ≤ 10000*(movingSocleFactorBits m+1) by dsimp [movingSocleFactorBits]; omega).trans (h _ hl)

private theorem movingSocleTupleBits_scaled {k m v : ℕ} (hm : 0 < m) (hk : k ≤ v) :
    10000*movingSocleTupleBits k m ≤ 3*m^2*v := by
  have hL : movingSocleFactorBits m*10000 ≤ m := Nat.div_mul_le_self _ _
  have h₁ := Nat.mul_le_mul (show 2*m+1 ≤ 3*m by omega) hk
  have h₂ := Nat.mul_le_mul h₁ hL
  dsimp [movingSocleTupleBits]
  nlinarith only [h₂]

theorem movingSocleTupleBits_light {k m : ℕ} (hm : 1000000 ≤ m) (hk : k ≤ m) :
    movingSocleTupleBits k m ≤ eventualLightSocleBits m := by
  let c := movingSocleTupleBits k m
  have hb := movingSocleTupleBits_scaled (by omega : 0 < m) hk
  change 10000*c ≤ _ at hb
  have h₂ : 135*(c+6)+(240*m^2+240*m+1080) ≤ m^3 := by
    nlinarith only [hb,Nat.mul_le_mul_right (m^2) hm,Nat.mul_le_mul_right m hm,hm]
  have h₃ : c+6 ≤ (m^3-(240*m^2+240*m+1080))/135 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  change c ≤ (m^3-(240*m^2+240*m+1080))/135-2+m/4-4
  omega

theorem movingSocleTupleBits_high {k m a : ℕ} (hm : 1000000 ≤ m) (ha : a < m)
    (hheavy : 5*m < 7*a) (hk : k ≤ m-(a+1)) :
    movingSocleTupleBits k m ≤ highSocleExcessBits a m := by
  let t := m-(a+1)
  let x := 2*a-5*t
  have ht : m = a+1+t := by dsimp [t]; omega
  have htop : 5*t ≤ 2*a := by omega
  have hx : x+7*t+2 = 2*m := by dsimp [x]; omega
  have h₁ := movingSocleTupleBits_scaled (by omega : 0 < m) hk
  change 10000*movingSocleTupleBits k m ≤ 3*m^2*t at h₁
  rw [Nat.mul_assoc 3] at h₁
  have h₂ : 180*movingSocleTupleBits k m ≤ m^2*t := by omega
  have h₃ : m^2 ≤ x^2+60*t^2 := by
    zify at hm hx ⊢
    have he : ((x : ℤ)+7*t)^2=(2*(m : ℤ)-2)^2 := congrArg (·^2) (by linarith only [hx])
    nlinarith only [he,sq_nonneg ((x : ℤ)-7*t),sq_nonneg ((m : ℤ)-4),hm]
  change movingSocleTupleBits k m ≤ (60*t^3+x^2*t)/180
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  nlinarith only [h₂,Nat.mul_le_mul_right t h₃]

end Erdos1160
