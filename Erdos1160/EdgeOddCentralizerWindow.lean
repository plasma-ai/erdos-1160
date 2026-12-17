module

public import Erdos1160.EdgeOddAutWindow
import Mathlib.Tactic.Linarith

/-! # A numerical rank window for arbitrary odd centralizers -/

public section

namespace Erdos1160

/-- The odd centralizer census and the peeled extension fibers fit under the relative dyadic budget. -/
theorem edgeOddAutBase_add_center_le_budget {a t s R m : ℕ} (ht : 1024 ≤ t)
    (ha : 16*(t+1) ≤ a) (hs : s ≤ t+1) (hR : 5*R ≤ t) (hm : a+1+t=m) :
    edgeOddAutBase a s R + (s^2*R+2*s^3) ≤ edgeOddAutBudget a m := by
  let l := Nat.clog 2 (m+1)
  have hl : l ≤ m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m))
  have hs₁ : 16*s ≤ a := (Nat.mul_le_mul_left 16 hs).trans ha
  have hs₂ := Nat.pow_le_pow_left hs₁ 2
  have hs₃ := Nat.mul_le_mul hs₂ (show s ≤ 2*t by omega)
  have hj := Nat.mul_le_mul (show 128*(a^2+2*s^2) ≤ 129*a^2 by nlinarith only [hs₂]) hR
  have ht₂ := Nat.mul_le_mul_left (a^2) ht
  have hsa := Nat.mul_le_mul_left a (show s ≤ a by omega)
  have haa : a ≤ a^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hnat : 9*(edgeOddAutBase a s R + (s^2*R+2*s^3) + t+3*l) ≤ 2*a^2*t := by
    unfold edgeOddAutBase
    nlinarith only [hs₃,hj,ht₂,hsa,haa,hl,hm,hs₁,ha,ht]
  have hreal : ((edgeOddAutBase a s R + (s^2*R+2*s^3) + t+3*l : ℕ) : ℝ) ≤
      2/9*(a:ℝ)^2*t := by
    have h : (9:ℝ)*((edgeOddAutBase a s R+(s^2*R+2*s^3)+t+3*l : ℕ) : ℝ) ≤ 2*(a:ℝ)^2*t := by exact_mod_cast hnat
    linarith
  have hgap := higmanExponent_add_relative_gap_ge a t (by omega)
  rw [hm] at hgap
  have hfloor := Nat.le_floor (hreal.trans hgap)
  change edgeOddAutBase a s R + (s^2*R+2*s^3) ≤
    ⌊higmanExponent m-higmanExponent (a+1)⌋₊-(m-(a+1)+3*l)
  omega

end Erdos1160

/-- info: 'Erdos1160.edgeOddAutBase_add_center_le_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.edgeOddAutBase_add_center_le_budget
