module

public import Erdos1160.CentralSquareExponentBounds
public import Erdos1160.CentralSquareGroupCount

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- The first exponent-two layer is central and its subgroup of squares has at least four elements. -/
def HasCentralSquaresLargeThirdLayer (G : FiniteGrp.{0}) : Prop :=
  ∃ s : ℕ, 2 ≤ s ∧ HasCentralSquaresOfThirdLayerOrder s G

private theorem rank_add_centralThirdLayer_le {G : FiniteGrp.{0}} {n s : ℕ}
    (hG : Nat.card G = 2 ^ n) (hs : HasCentralSquaresOfThirdLayerOrder s G) :
    Group.rank G + s ≤ n := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hindex : R.index = 2 ^ Group.rank G :=
    index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hle : 2 ^ s ≤ Nat.card R := by
    rw [← hs.2]
    exact Subgroup.card_le_of_le (exponentTwoLayer_le R)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (Group.rank G + s) = 2 ^ s * R.index := by rw [pow_add, hindex, mul_comm]
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hle
    _ = 2 ^ n := R.card_mul_index.trans hG

private theorem rank_centralSquares_thirdLayer_classes_le_effective {n d t s : ℕ} (hn : 172 ≤ n)
    (hdt : d + t = n) (ht : 2 ≤ t) (hs : 2 ≤ s) :
    (gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder s G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - 3 * n) := by
  let E := d * t + d.choose 2 * (t - s) + t * (t + 1) / 2 + 2
  have hcount := rank_centralSquares_thirdLayer_classes_le d t s
  rw [hdt] at hcount
  have hbound : (t + 1) ^ (t + 1) * 2 ^ (d * t + d.choose 2 * (t - s)) ≤ 2 ^ E := calc
    _ ≤ 2 ^ (t * (t + 1) / 2 + 2) * 2 ^ (d * t + d.choose 2 * (t - s)) :=
      Nat.mul_le_mul_right _ (central_abelian_product_bound_uniform_le t)
    _ = _ := by rw [← pow_add]; congr 1; dsimp [E]; omega
  have hE : (E : ℝ) ≤ higmanExponent (n + 1) - 3 * n := by
    have h' := central_profile_exponent_le hn hdt ht hs
    push_cast at h'
    dsimp [E]
    push_cast
    linarith only [h']
  calc
    _ ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hcount.trans hbound
    _ = (2 : ℝ) ^ (E : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

/-- Central first layers with at least four squares in that layer fit one term
of the effective 2-group upper bound, at every generating rank. -/
theorem central_squares_large_thirdLayer_classes_le (n : ℕ) (hn : 172 ≤ n) :
    (gWith HasCentralSquaresLargeThirdLayer (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  classical
  let I := {p : Fin (n + 1) × Fin (n + 1) // 2 ≤ p.2.val ∧ p.1.val + p.2.val ≤ n}
  let C (p : I) := classesWith (fun G => Group.rank G = p.1.1.val ∧
    HasCentralSquaresOfThirdLayerOrder p.1.2.val G) (2 ^ n)
  let _ (p : I) : Finite (C p) := (classesWith_finite _ _).to_subtype
  let code (p : (i : I) × C i) := p.2.val
  have hcover : classesWith HasCentralSquaresLargeThirdLayer (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, s, hs, hthird⟩, rfl⟩
    have hds := rank_add_centralThirdLayer_le hG hthird
    let p : I := ⟨(⟨Group.rank G, by omega⟩, ⟨s, by omega⟩), hs, hds⟩
    exact ⟨⟨p, ⟨cls G, G, ⟨hG, rfl, hthird⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith HasCentralSquaresLargeThirdLayer (2 ^ n) ≤ Nat.card ((p : I) × C p) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let _ : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ (n + 1) * (n + 1) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1), ← Nat.card_prod]
    exact Finite.card_subtype_le _
  have hI' : Fintype.card I ≤ 2 ^ (2 * n) := by
    have hdim := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    rw [two_mul, pow_add]
    exact hI.trans (Nat.mul_le_mul hdim hdim)
  let E := higmanExponent (n + 1) - 3 * n
  let B := (2 : ℝ) ^ E
  have hC (p : I) : (Nat.card (C p) : ℝ) ≤ B := by
    have hdt : p.1.1.val + (n - p.1.1.val) = n := by
      have h' := p.2.2
      omega
    have ht : 2 ≤ n - p.1.1.val := by
      have h' := p.2.2
      have hs := p.2.1
      omega
    exact rank_centralSquares_thirdLayer_classes_le_effective hn hdt ht p.2.1
  calc
    _ ≤ (Nat.card ((p : I) × C p) : ℝ) := by exact_mod_cast htotal
    _ = ∑ p : I, (Nat.card (C p) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _p : I, B := Finset.sum_le_sum fun p _ => hC p
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (2 * n : ℕ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hI') (by unfold B; positivity)
    _ = (2 : ℝ) ^ (2 * (n : ℝ) + E) := by
      rw [Real.rpow_add (by norm_num), ← Real.rpow_natCast]
      push_cast
      rfl
    _ = _ := by congr 1; dsimp [E]; ring

end Erdos1160

/-- info: 'Erdos1160.central_squares_large_thirdLayer_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_squares_large_thirdLayer_classes_le
