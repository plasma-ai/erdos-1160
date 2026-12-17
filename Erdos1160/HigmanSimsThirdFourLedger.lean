module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cancellation of the high second digits at ordinary third height two -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

theorem third_four_raw_cost {E x D r Q B z d s k : ℕ} (hk : k≤2) (hB : 1≤B)
    (hb : E+x*D+r^2+Q*B ≤ z*D+d*z+s*(r*2+k)+2^2) :
    E+x*D+r^2+Q ≤ z*D+d*z+s*(2*r+2)+4 := by
  nlinarith only [hb,Nat.mul_le_mul_left s hk,Nat.mul_le_mul_left Q hB]

theorem third_four_wedge_cost {A V r q D y z d s k F x : ℕ} (hk : k≤2) (hF : F≤s*r) (hq : q≤r)
    (hD : r≤D) (ht : r+y+x+2=z) (hp : A≤d*z+r*(2+y)+2^2)
    (hb : V≤(r-q)*D+r^2+2*d*q+2*(D-r)+F*2+s*k) :
    A+(V+2*8*d*q+y*(D-r))+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+2*s*r+2*s+4 := by
  have hrq := Nat.sub_add_cancel hq
  have hDr := Nat.sub_add_cancel hD
  have he : (r-q)*D+2*(D-r)+y*(D-r)+r*(2+y)+(x+q)*D=z*D := by
    nlinarith only [congrArg (·*D) hrq,congrArg (·*D) ht,congrArg (y*·) hDr,hDr]
  nlinarith only [he,hp,hb,Nat.mul_le_mul_left s hk,hF]

end Erdos1160.Higman
