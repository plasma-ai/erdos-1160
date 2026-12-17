module

public import Erdos1160.Hypotheses
public import Erdos1160.RankLayerProfileCount

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open CategoryTheory

namespace Erdos1160

private def thirdLayerTwoExponent (d k : ℕ) : ℕ :=
  4 + k * ((d + 1).choose 2 - k) + ((d + 1).choose 2 + d * k)

private theorem thirdLayerTwoExponent_le {d k n : ℕ} (hdk : d + k + 1 = n) (hr : 4 * n ≤ 5 * d) :
    (thirdLayerTwoExponent d k : ℝ) ≤ 8 / 125 * (n : ℝ) ^ 3 + 3 / 10 * (n : ℝ) ^ 2 + 4 := by
  let D := (d + 1).choose 2
  have hD : 2 * D ≤ (d + 1) * d := by
    dsimp [D]
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2]
    exact Nat.div_mul_le_self _ 2
  have hE : thirdLayerTwoExponent d k ≤ D * (k + 1) + d * k + 4 := by
    have hk := Nat.mul_le_mul_left k (Nat.sub_le D k)
    change 4 + k * (D - k) + (D + d * k) ≤ _
    nlinarith only [hk]
  have hEr : (thirdLayerTwoExponent d k : ℝ) ≤ (D : ℝ) * (k + 1) + (d : ℝ) * k + 4 := by
    exact_mod_cast hE
  have hDr : (D : ℝ) ≤ (d : ℝ) * (d + 1) / 2 := by
    have h : 2 * (D : ℝ) ≤ (d + 1 : ℝ) * d := by exact_mod_cast hD
    nlinarith only [h]
  have hsum : (d : ℝ) + k + 1 = n := by exact_mod_cast hdk
  have hRank : (4 : ℝ) * n ≤ 5 * d := by exact_mod_cast hr
  have ht : (k : ℝ) + 1 ≤ n / 5 := by linarith only [hsum, hRank]
  have hd : (d : ℝ) ≤ n := by linarith [show 0 ≤ (k : ℝ) by positivity]
  have hn : 0 ≤ (n : ℝ) := by positivity
  have ht₀ : 0 ≤ (k : ℝ) + 1 := by positivity
  have ht₁ : 0 ≤ (n : ℝ) - 5 * ((k : ℝ) + 1) := by linarith only [ht]
  have hquad : 0 ≤ 25 * ((k : ℝ) + 1) ^ 2 - 45 * n * ((k : ℝ) + 1) + 16 * (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg ht₁ hn, sq_nonneg ((k : ℝ) + 1), sq_nonneg (n : ℝ)]
  have hcubic : (d : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ 16 / 125 * (n : ℝ) ^ 3 := by
    rw [show (d : ℝ) = n - ((k : ℝ) + 1) by linarith only [hsum]]
    nlinarith only [mul_nonneg ht₁ hquad]
  have hcross : (d : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) ^ 2 / 5 := by
    have h := mul_le_mul hd ht ht₀ hn
    nlinarith only [h]
  nlinarith only [hEr, mul_le_mul_of_nonneg_right hDr ht₀, hcubic, hcross,
    show 0 ≤ (d : ℝ) by positivity]

private theorem rank_thirdLayerTwo_count_le {d k n : ℕ} (hdk : d + k + 1 = n)
    (hr : 4 * n ≤ 5 * d) :
    (gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (8 / 125 * (n : ℝ) ^ 3 + 3 / 10 * (n : ℝ) ^ 2 + 4) := by
  have hcount := rank_two_group_classes_profile_le d k 1
  rw [hdk] at hcount
  simp only [pow_one, one_pow, Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.add_zero, Nat.mul_one] at hcount
  have hpow :
      (4 * 2 ^ (k * ((d + 1).choose 2 - k))) * (4 * 2 ^ ((d + 1).choose 2 + d * k)) =
        2 ^ thirdLayerTwoExponent d k := by
    change (2 ^ 2 * 2 ^ (k * ((d + 1).choose 2 - k))) * (2 ^ 2 * 2 ^ ((d + 1).choose 2 + d * k)) = _
    simp only [← pow_add, thirdLayerTwoExponent]
    congr 1
    omega
  rw [hpow] at hcount
  calc
    _ ≤ ((2 ^ thirdLayerTwoExponent d k : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (2 : ℝ) ^ (thirdLayerTwoExponent d k : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (thirdLayerTwoExponent_le hdk hr)

private def ThirdLayerTwoMediumRank (n d : ℕ) : Prop := 4 * n ≤ 5 * d ∧ 6 * d < 5 * n

/-- The contribution of ranks from four fifths of the order exponent up to five sixths,
with third layer of order two, fits one term of the effective 2-group upper bound. -/
theorem medium_rank_thirdLayerTwo_classes_le (n : ℕ) (hn : 64 ≤ n) :
    (gWith (fun G => (4 * n ≤ 5 * Group.rank G ∧ 6 * Group.rank G < 5 * n) ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  classical
  let I := {d : Fin (n + 1) // ThirdLayerTwoMediumRank n d.val}
  let C (d : I) := classesWith (fun G => Group.rank G = d.1.val ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) (2 ^ n)
  let _ (d : I) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let code (p : (d : I) × C d) := p.2.val
  let P (G : FiniteGrp.{0}) := ThirdLayerTwoMediumRank n (Group.rank G) ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2
  have hcover : classesWith P (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hband, hthird⟩, rfl⟩
    have hd : Group.rank G < n + 1 := by
      have h := hband.2
      omega
    let d : I := ⟨⟨Group.rank G, hd⟩, hband⟩
    exact ⟨⟨d, ⟨cls G, G, ⟨hG, rfl, hthird⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith P (2 ^ n) ≤ Nat.card ((d : I) × C d) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let _ : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  let E := 8 / 125 * (n : ℝ) ^ 3 + 3 / 10 * (n : ℝ) ^ 2 + 4
  let B := (2 : ℝ) ^ E
  have hC (d : I) : (Nat.card (C d) : ℝ) ≤ B := by
    have hd : d.1.val + (n - d.1.val - 1) + 1 = n := by
      have h := d.2.2
      omega
    exact rank_thirdLayerTwo_count_le hd d.2.1
  have hlow : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have hexp : (n : ℝ) + E ≤ higmanExponent (n + 1) - n := by
    dsimp [E]
    unfold higmanExponent
    push_cast
    nlinarith only [hlow, mul_nonneg (sub_nonneg.mpr hlow) hn₀,
      mul_nonneg (sub_nonneg.mpr hlow) (sq_nonneg (n : ℝ))]
  calc
    _ ≤ (Nat.card ((d : I) × C d) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (Nat.card (C d) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _d : I, B := Finset.sum_le_sum fun d _ => hC d
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * B := by
      have h := hI.trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold B; positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) + E) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end Erdos1160

/-- info: 'Erdos1160.medium_rank_thirdLayerTwo_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.medium_rank_thirdLayerTwo_classes_le
