module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cancellation of the high second digits at ordinary third height three -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

theorem third_eight_raw_cost {E x D r Q B z d s k : ℕ} (hk : k≤4) (hB : 1≤B)
    (hb : E+x*D+r^2+Q*B ≤ z*D+d*z+s*(r*3+k)+3^2) :
    E+x*D+r^2+Q ≤ z*D+d*z+s*(3*r+4)+9 := by
  nlinarith only [hb,Nat.mul_le_mul_left s hk,Nat.mul_le_mul_left Q hB]

theorem third_eight_wedge_cost {A V r q D y z d s k F x : ℕ} (hk : k≤4) (hF : F≤s*r) (hq : q≤r)
    (hD : r≤D) (ht : r+y+x+3=z) (hp : A≤d*z+r*(3+y)+3^2)
    (hb : V≤(r-q)*D+r^2+2*d*q+3*(D-r)+F*3+s*k) :
    A+(V+2*8*d*q+y*(D-r))+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+3*s*r+4*s+9 := by
  have hrq := Nat.sub_add_cancel hq
  have hDr := Nat.sub_add_cancel hD
  have he : (r-q)*D+3*(D-r)+y*(D-r)+r*(3+y)+(x+q)*D=z*D := by
    nlinarith only [congrArg (·*D) hrq,congrArg (·*D) ht,congrArg (y*·) hDr,hDr]
  nlinarith only [he,hp,hb,Nat.mul_le_mul_left s hk,hF]

end Erdos1160.Higman
