module

public import Erdos1160.Hypotheses
public import Erdos1160.RankLayerProfileCount

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The rank and third-layer exponent ranges in the small third-layer count. -/
def MiddleRankSmallThirdLayerProfile (n d s : ℕ) : Prop :=
  ((2 * d ≤ n ∨ 4 * n ≤ 5 * d) ∧ 32 * s ≤ n) ∨ (3 * d ≤ n ∧ 7 * s ≤ n)

private def smallThirdLayerProfileExponent (d k s : ℕ) : ℕ :=
  2 + 2 * s + k * ((d + 1).choose 2 - k) +
    ((d + 1).choose 2 + d * k) * s + d * (s ^ 2 - s) / 2

private theorem smallThirdLayerProfileExponent_le {d k s n : ℕ} (h : d + k + s = n)
    (hprofile : MiddleRankSmallThirdLayerProfile n d s) :
    (smallThirdLayerProfileExponent d k s : ℝ) ≤
      9 / 128 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 / 8 + 2 * (n : ℝ) / 7 + 2 := by
  let D := (d + 1).choose 2
  have hD : 2 * D ≤ (d + 1) * d := by
    dsimp [D]
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2]
    exact Nat.div_mul_le_self _ 2
  have hE : smallThirdLayerProfileExponent d k s ≤ D * (k + s) + d * (k + s) * s + 2 + 2 * s := by
    have hk := Nat.mul_le_mul_left k (Nat.sub_le D k)
    have hs' := (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left d (Nat.sub_le (s ^ 2) s))
    change 2 + 2 * s + k * (D - k) + (D + d * k) * s + d * (s ^ 2 - s) / 2 ≤ _
    nlinarith only [hk, hs']
  let t : ℝ := (k : ℝ) + s
  have hEr : (smallThirdLayerProfileExponent d k s : ℝ) ≤
      (D : ℝ) * t + (d : ℝ) * t * s + 2 + 2 * s := by
    dsimp [t]
    exact_mod_cast hE
  have hDr : (D : ℝ) ≤ (d : ℝ) * (d + 1) / 2 := by
    have h' : 2 * (D : ℝ) ≤ (d + 1 : ℝ) * d := by exact_mod_cast hD
    nlinarith only [h']
  have hsum : (d : ℝ) + t = n := by dsimp [t]; exact_mod_cast (add_assoc d k s).symm ▸ h
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have hd₀ : 0 ≤ (d : ℝ) := by positivity
  have hs₀ : 0 ≤ (s : ℝ) := by positivity
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have hDmul := mul_le_mul_of_nonneg_right hDr ht₀
  rcases hprofile with ⟨hr, hs⟩ | ⟨hlow, hs⟩
  · have hS : (s : ℝ) ≤ n / 32 := by
      have h' : (32 : ℝ) * s ≤ n := by exact_mod_cast hs
      linarith only [h']
    rcases hr with hlow | hhigh
    · have hhalf : (d : ℝ) ≤ n / 2 := by
        have h' : (2 : ℝ) * d ≤ n := by exact_mod_cast hlow
        linarith only [h']
      have hcross : (d : ℝ) * t ≤ (n : ℝ) ^ 2 / 4 := by
        rw [← hsum]
        nlinarith only [sq_nonneg ((d : ℝ) - t)]
      have hcubic : (d : ℝ) ^ 2 * t ≤ (n : ℝ) ^ 3 / 8 := by
        nlinarith only [mul_le_mul_of_nonneg_right hhalf (mul_nonneg hd₀ ht₀),
          mul_le_mul_of_nonneg_left hcross (div_nonneg hn₀ (by norm_num : (0 : ℝ) ≤ 2))]
      have htail := mul_le_mul hcross hS hs₀ (by positivity : 0 ≤ (n : ℝ) ^ 2 / 4)
      nlinarith only [hEr, hDmul, hcross, hcubic, htail, hS, hn₀]
    · have hRank : (4 : ℝ) * n ≤ 5 * d := by exact_mod_cast hhigh
      have ht₁ : 0 ≤ (n : ℝ) - 5 * t := by linarith only [hsum, hRank]
      have hcross : (d : ℝ) * t ≤ 4 / 25 * (n : ℝ) ^ 2 := by
        rw [show (d : ℝ) = n - t by linarith only [hsum]]
        nlinarith only [mul_nonneg ht₁ (show 0 ≤ (4 : ℝ) * n - 5 * t by linarith only [ht₁, hn₀])]
      have hquad : 0 ≤ 25 * t ^ 2 - 45 * n * t + 16 * (n : ℝ) ^ 2 := by
        nlinarith only [mul_nonneg ht₁ hn₀, sq_nonneg t, sq_nonneg (n : ℝ)]
      have hcubic : (d : ℝ) ^ 2 * t ≤ 16 / 125 * (n : ℝ) ^ 3 := by
        rw [show (d : ℝ) = n - t by linarith only [hsum]]
        nlinarith only [mul_nonneg ht₁ hquad]
      have htail := mul_le_mul hcross hS hs₀ (by positivity : 0 ≤ 4 / 25 * (n : ℝ) ^ 2)
      nlinarith only [hEr, hDmul, hcross, hcubic, htail, hS, hn₀, sq_nonneg (n : ℝ),
        pow_nonneg hn₀ 3]
  · have hS : (s : ℝ) ≤ n / 7 := by
      have h' : (7 : ℝ) * s ≤ n := by exact_mod_cast hs
      linarith only [h']
    have hRank : (3 : ℝ) * d ≤ n := by exact_mod_cast hlow
    have hcross : (d : ℝ) * t ≤ 2 / 9 * (n : ℝ) ^ 2 := by
      rw [show t = n - (d : ℝ) by linarith only [hsum]]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hRank)
        (show 0 ≤ (2 : ℝ) * n - 3 * d by linarith only [hRank, hn₀])]
    have hcubic : (d : ℝ) ^ 2 * t ≤ 2 / 27 * (n : ℝ) ^ 3 := by
      have hd : (d : ℝ) ≤ n / 3 := by linarith only [hRank]
      nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hd₀ ht₀),
        mul_le_mul_of_nonneg_left hcross (div_nonneg hn₀ (by norm_num : (0 : ℝ) ≤ 3))]
    have htail := mul_le_mul hcross hS hs₀ (by positivity : 0 ≤ 2 / 9 * (n : ℝ) ^ 2)
    nlinarith only [hEr, hDmul, hcross, hcubic, htail, hS, sq_nonneg (n : ℝ), pow_nonneg hn₀ 3]

private theorem rank_smallThirdLayer_count_le {d k s n : ℕ} (h : d + k + s = n)
    (hprofile : MiddleRankSmallThirdLayerProfile n d s) :
    (gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (9 / 128 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 / 8 + 2 * (n : ℝ) / 7 + 2) := by
  have hcount := rank_two_group_classes_profile_le d k s
  rw [h] at hcount
  let D := (d + 1).choose 2
  have hpow : (4 * 2 ^ (k * (D - k))) * (4 ^ s * 2 ^ ((D + d * k) * s + d * (s ^ 2 - s) / 2)) =
      2 ^ smallThirdLayerProfileExponent d k s := by
    change (2 ^ 2 * 2 ^ (k * (D - k))) * ((2 ^ 2) ^ s * 2 ^ ((D + d * k) * s + d * (s ^ 2 - s) / 2)) = _
    simp only [← pow_mul, ← pow_add, smallThirdLayerProfileExponent, D]
    congr 1
    omega
  change _ ≤ (4 * 2 ^ (k * (D - k))) * (4 ^ s * 2 ^ ((D + d * k) * s + d * (s ^ 2 - s) / 2)) at hcount
  rw [hpow] at hcount
  calc
    _ ≤ ((2 ^ smallThirdLayerProfileExponent d k s : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (2 : ℝ) ^ (smallThirdLayerProfileExponent d k s : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (smallThirdLayerProfileExponent_le h hprofile)

private theorem rank_add_thirdLayerExponent_le {G : Type*} [Group G] [Finite G] {n s : ℕ}
    (hG : Nat.card G = 2 ^ n)
    (hs : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s) :
    Group.rank G + s ≤ n := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hindex : R.index = 2 ^ Group.rank G :=
    index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hle : 2 ^ s ≤ Nat.card R := by
    rw [← hs]
    exact Subgroup.card_le_of_le (exponentTwoLayer_le R)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (Group.rank G + s) = 2 ^ s * R.index := by rw [pow_add, hindex, mul_comm]
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hle
    _ = 2 ^ n := R.card_mul_index.trans hG

/-- The intermediate ranks with third layer of order `2 ^ s` for `2 ≤ s`
in the specified small third-layer profiles. -/
def MiddleRankSmallThirdLayer (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  n < 6 * Group.rank G ∧ 6 * Group.rank G < 5 * n ∧
    ∃ s : ℕ, 2 ≤ s ∧ MiddleRankSmallThirdLayerProfile n (Group.rank G) s ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s

/-- The combined contribution of these ranks and third-layer sizes fits one term
of the effective 2-group upper bound. -/
theorem middle_rank_smallThirdLayer_classes_le (n : ℕ) (hn : 104 ≤ n) :
    (gWith (MiddleRankSmallThirdLayer n) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  classical
  let I := {p : Fin (n + 1) × Fin (n + 1) // n < 6 * p.1.val ∧ 6 * p.1.val < 5 * n ∧
    2 ≤ p.2.val ∧ MiddleRankSmallThirdLayerProfile n p.1.val p.2.val ∧ p.1.val + p.2.val ≤ n}
  let C (p : I) := classesWith (fun G => Group.rank G = p.1.1.val ∧
    Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ p.1.2.val) (2 ^ n)
  let _ (p : I) : Finite (C p) := (classesWith_finite _ _).to_subtype
  let code (p : (i : I) × C i) := p.2.val
  have hcover : classesWith (MiddleRankSmallThirdLayer n) (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hlow, hhigh, s, hs₀, hprofile, hthird⟩, rfl⟩
    have hds := rank_add_thirdLayerExponent_le hG hthird
    let p : I := ⟨(⟨Group.rank G, by omega⟩, ⟨s, by omega⟩), hlow, hhigh, hs₀, hprofile, hds⟩
    exact ⟨⟨p, ⟨cls G, G, ⟨hG, rfl, hthird⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith (MiddleRankSmallThirdLayer n) (2 ^ n) ≤ Nat.card ((p : I) × C p) :=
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
  let E := 9 / 128 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 / 8 + 2 * (n : ℝ) / 7 + 2
  let B := (2 : ℝ) ^ E
  have hC (p : I) : (Nat.card (C p) : ℝ) ≤ B := by
    have hdk : p.1.1.val + (n - p.1.1.val - p.1.2.val) + p.1.2.val = n := by
      have h' := p.2.2.2.2.2
      omega
    exact rank_smallThirdLayer_count_le hdk p.2.2.2.2.1
  have hlow : (104 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have hexp : 2 * (n : ℝ) + E ≤ higmanExponent (n + 1) - n := by
    dsimp [E]
    unfold higmanExponent
    push_cast
    nlinarith only [hlow, mul_nonneg (sub_nonneg.mpr hlow) hn₀,
      mul_nonneg (sub_nonneg.mpr hlow) (sq_nonneg (n : ℝ))]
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
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end Erdos1160

/-- info: 'Erdos1160.middle_rank_smallThirdLayer_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.middle_rank_smallThirdLayer_classes_le
