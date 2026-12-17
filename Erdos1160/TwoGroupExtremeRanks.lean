module

public import Erdos1160.Hypotheses
public import Erdos1160.RankKernelCount

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The 2-group count at small and large generating ranks
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private def ExtremeRank (n d : ℕ) : Prop := 6 * d ≤ n ∨ 5 * n ≤ 6 * d

private theorem rank_le_order_exponent (n : ℕ) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n) :
    Group.rank G ≤ n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card hG
  have hdiv := (exponentTwoLayer (⊤ : Subgroup G)).index_dvd_card
  rw [index_exponentTwoLayer_top_of_isPGroup hP, hG] at hdiv
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.le_of_dvd (Nat.two_pow_pos n) hdiv)

private theorem twice_rank_count_exponent_le (d t : ℕ) :
    2 * ((d + 1).choose 2 * t + d * (t ^ 2 - t) / 2) ≤ d * t * (d + t) := by
  have hd : 2 * (d + 1).choose 2 ≤ (d + 1) * d := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2]
    exact Nat.div_mul_le_self _ 2
  have ht := Nat.div_mul_le_self (d * (t ^ 2 - t)) 2
  have hsub : t ^ 2 - t + t = t ^ 2 :=
    Nat.sub_add_cancel (Nat.le_self_pow (by decide) t)
  have hsub' := congrArg (d * ·) hsub
  rw [mul_add] at hsub'
  nlinarith only [Nat.mul_le_mul_right t hd, ht, hsub']

/-- Sum the counts at each generator rank for groups of order a power of two. -/
theorem g_two_pow_le_sum_rank (a : ℕ) :
    g (2 ^ a) ≤ ∑ d : Fin (a + 1), gWith (fun G : FiniteGrp.{0} => Group.rank G = d.val) (2 ^ a) := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a}
  let Y (d : Fin (a + 1)) := classesWith (fun G => Group.rank G = d.val) (2 ^ a)
  have hcover (x : X) : ∃ d : Fin (a + 1), x.val ∈ Y d := by
    obtain ⟨G, hG, hcls⟩ := x.property
    let d : Fin (a + 1) := ⟨Group.rank G, Nat.lt_succ_of_le (rank_le_order_exponent a G hG)⟩
    exact ⟨d, G, ⟨hG, rfl⟩, hcls⟩
  let e (x : X) : Σ d : Fin (a + 1), Y d := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ d : Fin (a + 1), Y d => z.2.val) h)
  let : Finite X := classes_finite (2 ^ a)
  let (d : Fin (a + 1)) : Finite (Y d) := classesWith_finite _ _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ d : Fin (a + 1), Y d) := Nat.card_le_card_of_injective e he
    _ = _ := Nat.card_sigma

/-- The sum over generating ranks gives a uniform cubic upper bound for binary groups. -/
theorem g_two_pow_le_rank_cubic (n : ℕ) : g (2^n) ≤ 2^(n^3/8+3*n) := by
  classical
  let A := n^3/8+2*n
  have hcell (i : Fin (n+1)) : gWith (fun G => Group.rank G=i.val) (2^n) ≤ 2^A := by
    let d := i.val
    let t := n-d
    have hi := i.isLt
    have hdt : d+t=n := by dsimp [d,t]; omega
    let E := (d+1).choose 2*t+d*(t^2-t)/2
    have hE := twice_rank_count_exponent_le d t
    change 2*E ≤ d*t*(d+t) at hE
    rw [hdt] at hE
    have hs : 4*d*t ≤ n^2 := by
      rw [← hdt]
      have h : 4*(d:ℤ)*t ≤ (d+t)^2 := by nlinarith only [sq_nonneg ((d:ℤ)-t)]
      exact_mod_cast h
    have he : 8*E ≤ n^3 := by nlinarith only [hE,Nat.mul_le_mul_right n hs]
    have hc := rank_two_group_classes_le d t
    rw [hdt] at hc
    apply hc.trans
    rw [show 4^t = 2^(2*t) by rw [pow_mul]; rfl,←pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by dsimp only [A]; omega)
  calc
    _ ≤ ∑ i : Fin (n+1), gWith (fun G => Group.rank G=i.val) (2^n) := g_two_pow_le_sum_rank n
    _ ≤ ∑ _ : Fin (n+1), 2^A := sum_le_sum fun i _ => hcell i
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply (Nat.mul_le_mul_right (2^A) (Nat.lt_two_pow_self (n:=n))).trans
      rw [←pow_add]
      exact Nat.pow_le_pow_right Nat.two_pos (by dsimp [A]; omega)

private theorem rank_product_le {d t n : ℕ} (hdt : d + t = n) (hext : ExtremeRank n d) :
    (d : ℝ) * t ≤ 5 / 36 * (n : ℝ) ^ 2 := by
  have hsum : (d : ℝ) + t = n := by exact_mod_cast hdt
  have hn : (0 : ℝ) ≤ n := by positivity
  rcases hext with hd | hd
  · have h : 6 * (d : ℝ) ≤ n := by exact_mod_cast hd
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5 * (n : ℝ) - 6 * d by linarith)
    rw [← hsum] at hprod ⊢
    nlinarith only [hprod]
  · have h : 6 * (t : ℝ) ≤ n := by
      have hd' : 5 * (n : ℝ) ≤ 6 * d := by exact_mod_cast hd
      linarith
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5 * (n : ℝ) - 6 * t by linarith)
    rw [← hsum] at hprod ⊢
    nlinarith only [hprod]

private theorem rank_count_extreme_le {d t n : ℕ} (hdt : d + t = n) (hext : ExtremeRank n d) :
    (gWith (fun G => Group.rank G = d) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (5 / 72 * (n : ℝ) ^ 3 + 2 * n) := by
  let A := (d + 1).choose 2 * t + d * (t ^ 2 - t) / 2
  have hA : 2 * (A : ℝ) ≤ (d : ℝ) * t * (d + t) := by
    exact_mod_cast twice_rank_count_exponent_le d t
  have hn : (0 : ℝ) ≤ n := by positivity
  have hsum : (d : ℝ) + t = n := by exact_mod_cast hdt
  have ht : (t : ℝ) ≤ n := by
    have hd : (0 : ℝ) ≤ d := by positivity
    linarith
  have hprod := mul_le_mul_of_nonneg_right (rank_product_le hdt hext) hn
  have hexp : 2 * (t : ℝ) + A ≤ 5 / 72 * (n : ℝ) ^ 3 + 2 * n := by
    rw [hsum] at hA
    nlinarith only [hA, hprod, ht]
  have hc : gWith (fun G => Group.rank G = d) (2 ^ n) ≤ 4 ^ t * 2 ^ A :=
    hdt ▸ rank_two_group_classes_le d t
  have hpow : 4 ^ t * 2 ^ A = (2 : ℕ) ^ (2 * t + A) := by
    calc
      _ = ((2 : ℕ) ^ 2) ^ t * 2 ^ A := rfl
      _ = _ := by rw [← pow_mul, ← pow_add]
  calc
    _ ≤ ((4 ^ t * 2 ^ A : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (2 : ℝ) ^ (2 * (t : ℝ) + A) := by rw [hpow, Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- Ranks at most one sixth or at least five sixths of the order exponent
fit within one term of the effective 2-group upper bound. -/
theorem extreme_rank_two_group_classes_le (n : ℕ) (hn : 64 ≤ n) :
    (gWith (fun G => 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  classical
  let I := {d : Fin (n + 1) // ExtremeRank n d.val}
  let C (d : I) := classesWith (fun G => Group.rank G = d.1.val) (2 ^ n)
  let _ (d : I) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let code (k : (d : I) × C d) := k.2.val
  have hcover : classesWith (fun G => ExtremeRank n (Group.rank G)) (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    let d : I := ⟨⟨Group.rank G, Nat.lt_succ_of_le (rank_le_order_exponent n G hG)⟩, hP⟩
    exact ⟨⟨d, ⟨cls G, G, ⟨hG, rfl⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith (fun G => ExtremeRank n (Group.rank G)) (2 ^ n) ≤
      Nat.card ((d : I) × C d) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let _ : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let B := (2 : ℝ) ^ (5 / 72 * (n : ℝ) ^ 3 + 2 * n)
  have hC (d : I) : (Nat.card (C d) : ℝ) ≤ B := by
    have hd : d.1.val + (n - d.1.val) = n :=
      Nat.add_sub_of_le (Nat.le_of_lt_succ d.1.isLt)
    exact rank_count_extreme_le hd d.2
  have hlow : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) ≤ n := by positivity
  have hExp : 5 / 72 * (n : ℝ) ^ 3 + 3 * n ≤ higmanExponent (n + 1) - n := by
    unfold higmanExponent
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) (sq_nonneg (n : ℝ)),
      mul_nonneg (sub_nonneg.mpr hlow) hn', hlow]
  calc
    _ ≤ (Nat.card ((d : I) × C d) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (Nat.card (C d) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _d : I, B := Finset.sum_le_sum fun d _ => hC d
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * B := by
      have h := hI.trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold B; positivity)
    _ = (2 : ℝ) ^ (5 / 72 * (n : ℝ) ^ 3 + 3 * n) := by
      unfold B
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp

end Erdos1160

/-- info: 'Erdos1160.extreme_rank_two_group_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.extreme_rank_two_group_classes_le

/-- info: 'Erdos1160.g_two_pow_le_rank_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_le_rank_cubic
