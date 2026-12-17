module

public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-! # Eight-wedge digit costs with arbitrary higher layers -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Ten independent leading rows absorb the mixed digits at every third height when
the generating rank is at least five thirds of its order complement. -/
theorem unrestricted_eight_wedge_cost {m d z s r H K x E : ℕ} (hm : 256≤m)
    (hdz : d+z=m) (hrank : 5*z≤3*d) (hs : 12≤s) (hrh : r+H≤z)
    (hT : 2*K≤z^2)
    (hcost : E+(x+(s-2))*d.choose 2 ≤
      z*d.choose 2+d*z+r^2+18*d*(s-2)+s*K+H^2) :
    E+2*d.choose 2 ≤ z*d.choose 2+d*z := by
  let D := d.choose 2
  let q := s-2
  have hq : 10≤q := by dsimp only [q]; omega
  have hsq : s=q+2 := by dsimp only [q]; omega
  change E+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+s*K+H^2 at hcost
  have hd : 160≤d := by omega
  have hD := Nat.choose_succ_right_eq d 1
  rw [Nat.choose_one_right] at hD
  change D*2=d*(d-1) at hD
  have hd' : d-1+1=d := by omega
  have hD' : 2*D+d=d^2 := by nlinarith only [hD,congrArg (d*·) hd']
  have hDZ : 4*z^2≤3*D := by
    nlinarith only [Nat.pow_le_pow_left hrank 2,hD',Nat.mul_le_mul_right d hd]
  have hD72 : 72*d≤D := by nlinarith only [hD',Nat.mul_le_mul_right d hd]
  have hRH : r^2+H^2≤z^2 := by
    nlinarith only [Nat.pow_le_pow_left hrh 2,Nat.zero_le (r*H)]
  have hK : 8*K≤3*D := by omega
  have hmix := Nat.mul_le_mul_left s hK
  rw [hsq] at hmix
  have hh := Nat.mul_le_mul_right q hD72
  have hqD := Nat.mul_le_mul_right D hq
  rw [hsq] at hcost
  change E+2*D ≤ z*D+d*z
  nlinarith only [hcost,hmix,hh,hqD,hRH,hDZ,Nat.zero_le (x*D),Nat.zero_le D]

/-- The second-factor rank bounds the least core after the eight-wedge and variable-wedge rows are counted. -/
def wedgeCoreCap (r : ℕ) : ℕ :=
  min (r+1) (min (max 11 ((r+57)/9)) (max 95 (2+Nat.sqrt (2*(r+3)))))

end Erdos1160.Higman
