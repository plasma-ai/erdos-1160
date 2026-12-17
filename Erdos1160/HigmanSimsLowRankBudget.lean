module

public import Erdos1160.HigmanSimsFirstHeightUnion
import all Erdos1160.HigmanSimsFirstHeightBudget

/-!
# Off-critical rank budgets for arbitrary first and second radices
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

private theorem lowRank_reserve {z d m : ℝ} (hz : 1048576 ≤ z) (hd : 0 ≤ d)
    (hm : d+z=m) (hlo : 3*d ≤ 5*z) :
    z*d^2/2+z^3/64+10*m^2 ≤ 2/27*m^3-5/2*m^2 := by
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have h₁ := mul_nonneg (sub_nonneg.mpr hlo) hd
  have h₂ : 0 ≤ 17*z^2+75*d*z-36*d^2 := by
    nlinarith only [h₁,sq_nonneg z,mul_nonneg hd hz₀]
  have hdef := mul_nonneg (sub_nonneg.mpr hlo) h₂
  have hlarge := mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z)
  have hm₂ : m^2 ≤ (8*z/3)^2 := by
    apply pow_le_pow_left₀ (by linarith only [hd,hz₀,hm]) (by linarith only [hm,hlo]) 2
  rw [← hm] at hm₂ ⊢
  nlinarith only [hdef,hlarge,hm₂,sq_nonneg z]

private theorem lowRank_reserve_of_rank_le_complement {z d m : ℝ} (hz : 65536 ≤ z)
    (hd : 0 ≤ d) (hm : d+z=m) (hlo : d ≤ z) :
    z*d^2/2+z^3/64+10*m^2 ≤ 2/27*m^3-5/2*m^2 := by
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have hgap : z ≤ 2*z-d := by linarith only [hlo]
  have hs := mul_le_mul hgap hgap hz₀ (hz₀.trans hgap)
  have hp := mul_le_mul hs (show z ≤ 4*d+z by linarith only [hd]) hz₀ (mul_self_nonneg _)
  have hm₂ := pow_le_pow_left₀ (show 0 ≤ m by linarith only [hm,hd,hz₀])
    (show m ≤ 2*z by linarith only [hm,hlo]) 2
  rw [← hm] at hm₂ ⊢
  nlinarith only [hp,hm₂,mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z),sq_nonneg z]

/-- A low-rank chart with arbitrary radices fits the common quadratic
metadata allowance when the first excess and cubic deficit pay its mixed cost. -/
theorem SimsOuterProfile.Witness.lowRank_exponent_of_mixed_cost_range {G : Type} [Group G] [Finite G]
    (W : P.Witness G) (hc : 3 ≤ c) (hd : d ≤ m)
    (hz : 1048576 ≤ m-d ∨ (65536 ≤ m-d ∧ d ≤ m-d)) (hrank : 3*d ≤ 5*(m-d))
    (hpaid : 64*P.coreSize*(P.layout.layerSize 2*P.tailHeight+P.higherPairs) ≤
      (m-d)^3+64*P.firstExcess*d.choose 2) :
    (P.totalExponent : ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 := by
  let z := m-d
  let s := P.coreSize
  let H := P.tailHeight
  let r := P.layout.layerSize 2
  let T := P.higherPairs
  let x := P.firstExcess
  have hm : d+z=m := Nat.add_sub_of_le hd
  have h := W.totalExponent_add_firstExcess_le hc
  have hH : H^2 ≤ z^2 := (height_pair_bounds (P := P) hc).1
  have hbase : P.totalExponent+x*d.choose 2 ≤ z*d.choose 2+d*z+s*(r*H+T)+H^2 :=
    le_trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)) h
  have hraw : 64*P.totalExponent ≤ 64*z*d.choose 2+64*d*z+z^3+64*z^2 := by
    change 64*s*(r*H+T) ≤ z^3+64*x*d.choose 2 at hpaid
    nlinarith only [hbase,hpaid,hH]
  have hR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hm' : (d:ℝ)+z=m := by exact_mod_cast hm
  have hbudget : (z:ℝ)*(d:ℝ)^2/2+(z:ℝ)^3/64+10*(m:ℝ)^2 ≤ 2/27*(m:ℝ)^3-5/2*(m:ℝ)^2 := by
    rcases hz with hlarge | ⟨hlarge,hlo⟩
    · exact lowRank_reserve (by exact_mod_cast hlarge) (Nat.cast_nonneg (α := ℝ) d)
        hm' (by exact_mod_cast hrank)
    · exact lowRank_reserve_of_rank_le_complement (by exact_mod_cast hlarge)
        (Nat.cast_nonneg (α := ℝ) d) hm' (by exact_mod_cast hlo)
  rw [← hm'] at hbudget ⊢
  nlinarith only [hR,hbudget,sq_nonneg (d:ℝ),sq_nonneg (z:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) z)]

/-- A low-rank chart with arbitrary radices fits the common quadratic
metadata allowance when the first excess and cubic deficit pay its mixed cost. -/
theorem SimsOuterProfile.Witness.lowRank_exponent_of_mixed_cost {G : Type} [Group G] [Finite G]
    (W : P.Witness G) (hc : 3 ≤ c) (hd : d ≤ m) (hz : 1048576 ≤ m-d) (hrank : 3*d ≤ 5*(m-d))
    (hpaid : 64*P.coreSize*(P.layout.layerSize 2*P.tailHeight+P.higherPairs) ≤
      (m-d)^3+64*P.firstExcess*d.choose 2) :
    (P.totalExponent : ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 :=
  W.lowRank_exponent_of_mixed_cost_range hc hd (Or.inl hz) hrank hpaid

/-- This sufficient condition uses only the core, rank and first-layer
excess, with no hypothesis on the distribution of the later heights. -/
theorem lowRank_mixed_cost_of_core (hc : 3 ≤ c)
    (hpaid : 32*P.coreSize*(m-d)^2 ≤ (m-d)^3+64*P.firstExcess*d.choose 2) :
    64*P.coreSize*(P.layout.layerSize 2*P.tailHeight+P.higherPairs) ≤
      (m-d)^3+64*P.firstExcess*d.choose 2 := by
  have h := (height_pair_bounds (P := P) hc).2.1
  nlinarith only [Nat.mul_le_mul_left (32*P.coreSize) h,hpaid]

/-- Below the critical ranks, the large-core wedge charge and the cubic
deficit absorb the mixed rows once twice the rank exceeds the order
complement by 16384. -/
theorem lowRank_wedge_budget {s r : ℕ} (hd : d ≤ m)
    (hlo : m-d+16384 ≤ 2*d) (hhi : 3*d ≤ 5*(m-d)) (hr : r ≤ m-d) (hs : 2 ≤ s) (hq : s-2 ≤ r) :
    let z := m-d
    let H := z-r
    let q := s-2
    let D := d.choose 2
    (((r-q)*D+r^2+2*d*q+H*(D-r)+s*r*H+s*(H^2/2):ℕ):ℝ) ≤
      (2/27:ℝ)*m^3-5*m^2 := by
  intro z H q D
  have hm : d+z=m := Nat.add_sub_of_le hd
  have he : r+H=z := Nat.add_sub_of_le hr
  have hbr : (r-q)*D+H*(D-r) ≤ (z-q)*D := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left H (Nat.sub_le D r)) _).trans_eq ?_
    rw [← Nat.add_mul]
    congr 1
    dsimp only [H,q,z]; omega
  have hbrR := (Nat.cast_le (α := ℝ)).mpr hbr
  push_cast only [Nat.cast_add,Nat.cast_mul] at hbrR
  rw [Nat.cast_sub (show q ≤ z from hq.trans hr)] at hbrR
  have hh : (↑(H^2/2:ℕ):ℝ) ≤ (H:ℝ)^2/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast Nat.div_mul_le_self (H^2) 2
  have he' : (r:ℝ)+H=z := by exact_mod_cast he
  have htail : (r:ℝ)*H+(↑(H^2/2:ℕ):ℝ) ≤ ((z:ℝ)^2-r^2)/2 := by
    rw [← he']; nlinarith only [hh]
  have hsm : s ≤ m+2 := by change r ≤ z at hr; omega
  have hs' : (s:ℝ) ≤ m+2 := by exact_mod_cast hsm
  have hq' : (q:ℝ) = s-2 := Nat.cast_sub hs
  have hD : (D:ℝ) = (d:ℝ)*((d:ℝ)-1)/2 := Nat.cast_choose_two ℝ d
  have hm' : (d:ℝ)+z=m := by exact_mod_cast hm
  have hr' : (r:ℝ)^2 ≤ (z:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 2
  have hlo' : (z:ℝ)+16384 ≤ 2*d := by exact_mod_cast hlo
  have hhi' : 3*(d:ℝ) ≤ 5*z := by exact_mod_cast hhi
  let t : ℝ := (2*z-(d:ℝ))/3
  have ht : 0 ≤ t := by dsimp only [t]; linarith only [hhi', Nat.cast_nonneg (α := ℝ) z]
  have hcube : (r:ℝ)*((z:ℝ)^2-(d:ℝ)^2-(r:ℝ)^2) ≤ 2*t^3 := by
    have h := mul_nonneg (sq_nonneg ((r:ℝ)-t)) (show 0 ≤ (r:ℝ)+2*t by positivity)
    have h' := mul_nonneg (sq_nonneg (2*(d:ℝ)-z)) (Nat.cast_nonneg (α := ℝ) r)
    dsimp only [t] at h ⊢
    nlinarith only [h,h']
  have hcs : (s:ℝ)*((z:ℝ)^2-(d:ℝ)^2-(r:ℝ)^2) ≤ 2*t^3+2*(z:ℝ)^2 := by
    by_cases hp : 0 ≤ (z:ℝ)^2-(d:ℝ)^2-(r:ℝ)^2
    · have hsr : (s:ℝ) ≤ r+2 := by exact_mod_cast (show s ≤ r+2 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right hsr hp,hcube,sq_nonneg (d:ℝ),sq_nonneg (r:ℝ)]
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) s) (le_of_not_ge hp),
        pow_nonneg ht 3,sq_nonneg (z:ℝ)]
  have hmsq : (m:ℝ)^2 ≤ (8*(2*z-(d:ℝ)))^2 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith only [hm',hhi']) 2
  have hdef := mul_le_mul_of_nonneg_left (show (16384:ℝ) ≤ 2*d-(z:ℝ) by linarith only [hlo'])
    (sq_nonneg (2*(z:ℝ)-d))
  have hbudget : (z:ℝ)*d^2/2+t^3+12*(m:ℝ)^2 ≤ 2/27*(m:ℝ)^3 := by
    dsimp only [t]
    rw [← hm'] at hmsq ⊢
    nlinarith only [hdef,hmsq,sq_nonneg (2*(z:ℝ)-d)]
  have htail' := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (α := ℝ) s)
  have hsd := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) d)
  rw [hD,hq'] at hbrR
  rw [← hm'] at hsd hbudget ⊢
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hD,hq']
  nlinarith only [hbrR,htail',hr',hbudget,hsd,hcs,sq_nonneg (d:ℝ),sq_nonneg (z:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) z),
    Nat.cast_nonneg (α := ℝ) d]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.lowRank_exponent_of_mixed_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.lowRank_exponent_of_mixed_cost

/--
info: 'Erdos1160.Higman.lowRank_wedge_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.lowRank_wedge_budget
