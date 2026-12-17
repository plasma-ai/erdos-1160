module

public import Erdos1160.SocleProfileCount
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A cubic allowance for a variable simple-type census -/

public section

open Finset

namespace Erdos1160

private theorem six_mul_sq_mul_le_add_cube (x y : ℕ) : 6*x^2*y ≤ (x+y)^3 := by
  have h : 6*(x : ℤ)^2*(y : ℤ) ≤ ((x : ℤ)+(y : ℤ))^3 := by
    have hpos : 0 ≤ 4*(x : ℤ)+(y : ℤ) := by positivity
    have hxy : 0 ≤ (x : ℤ)^2*(y : ℤ) := by positivity
    nlinarith only [mul_nonneg (sq_nonneg ((x : ℤ)-2*(y : ℤ))) hpos,hxy]
  exact_mod_cast h

/-- The orders of the component automorphism groups and the factor permutations use
at most one third of the binary cubic budget, independently of the simple-type census. -/
theorem growing_socle_tuple_cost_le (T : ℕ → ℕ) {d k s : ℕ} (r : Fin k → ℕ)
    (hd : 0 < d) (hsize : d ≤ 2^s) (hr : ∀ i, 0 < r i) (hdiv : (∏ i, r i) ∣ d)
    (hfactor : ∀ i, 1 ≤ (r i).primeFactorsList.length)
    (htype : ∀ i, T (r i) ≤ (r i)^(s^2/3)) :
    socleTupleCostWith T r d ≤ 2^(2*(s^3/3)) := by
  classical
  let D := ∏ i, r i
  let e (i : Fin k) := (r i).primeFactorsList.length
  let p := ∑ i, e i
  let q := (d/D).primeFactorsList.length
  let x := s-q
  have hD : 0 < D := Finset.prod_pos fun i _ => hr i
  have hDd : D ≤ d := Nat.le_of_dvd hd hdiv
  have hprod : 2^p ≤ D := by
    change 2^(∑ i, e i) ≤ ∏ i, r i
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => two_pow_primeFactorsList_length_le (hr i).ne'
  have hq : 2^q ≤ d/D := two_pow_primeFactorsList_length_le (Nat.div_pos hDd hD).ne'
  have hDq : D*2^q ≤ 2^s :=
    ((Nat.mul_le_mul_left D hq).trans_eq (Nat.mul_div_cancel' hdiv)).trans hsize
  have hqs : q ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    ((Nat.le_mul_of_pos_left _ hD).trans hDq)
  have hsum : x+q = s := Nat.sub_add_cancel hqs
  have hDx : D ≤ 2^x := by
    apply Nat.le_of_mul_le_mul_right (c := 2^q) _ (Nat.two_pow_pos q)
    rw [← pow_add,hsum]
    exact hDq
  have hpx : p ≤ x := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hprod.trans hDx)
  have hkp : k ≤ p := by
    have h : ∑ _ : Fin k, (1 : ℕ) ≤ ∑ i, e i := Finset.sum_le_sum fun i _ => hfactor i
    simpa [p] using h
  have hkD : k ≤ D := (hkp.trans (Nat.lt_two_pow_self (n := p)).le).trans hprod
  have haut : (∏ i, (r i)^(e i)) ≤ D^p := by
    change _ ≤ D^(∑ i, e i)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left
      (Nat.le_of_dvd hD (Finset.dvd_prod_of_mem r (Finset.mem_univ i))) _
  have hperm : k.factorial ≤ D^k := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hkD _)
  have hbase : (∏ i, (r i)^(e i))*k.factorial ≤ D^(p+k) := by
    rw [pow_add]
    exact Nat.mul_le_mul haut hperm
  have hcost : x*(p+k)*q ≤ s^3/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have hpk : p+k ≤ 2*x := by omega
    have hh := Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right q (Nat.mul_le_mul_left x hpk))
    have hc := six_mul_sq_mul_le_add_cube x q
    rw [hsum] at hc
    nlinarith only [hh,hc]
  have houter : ((∏ i, (r i)^(e i))*k.factorial)^q ≤ 2^(s^3/3) := by
    calc
      _ ≤ ((2^x)^(p+k))^q := Nat.pow_le_pow_left (hbase.trans (Nat.pow_le_pow_left hDx _)) _
      _ = 2^(x*(p+k)*q) := by simp only [← pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right Nat.two_pos hcost
  have ht : (∏ i, T (r i)) ≤ D^(s^2/3) := by
    change _ ≤ (∏ i, r i)^(s^2/3)
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod fun i _ => htype i
  have hsbits : s*(s^2/3) ≤ s^3/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have h := Nat.mul_le_mul_left s (Nat.div_mul_le_self (s^2) 3)
    nlinarith only [h]
  have htypes : (∏ i, T (r i)) ≤ 2^(s^3/3) := by
    calc
      _ ≤ (2^s)^(s^2/3) := ht.trans (Nat.pow_le_pow_left (hDd.trans hsize) _)
      _ = 2^(s*(s^2/3)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right Nat.two_pos hsbits
  change (∏ i, T (r i))*((∏ i, (r i)^(e i))*k.factorial)^q ≤ _
  calc
    _ ≤ 2^(s^3/3)*2^(s^3/3) := Nat.mul_le_mul htypes houter
    _ = _ := by rw [← pow_add,two_mul]

end Erdos1160

/-- info: 'Erdos1160.growing_socle_tuple_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.growing_socle_tuple_cost_le
