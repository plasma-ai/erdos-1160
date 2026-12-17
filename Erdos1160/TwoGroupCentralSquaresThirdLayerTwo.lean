module

public import Erdos1160.CentralC4NormalizedLifts
public import Erdos1160.CentralSquareExponentBounds
public import Erdos1160.CentralSquareKernelSplit
public import Erdos1160.CentralSquareNormalizedCount

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem card_exponentTwoLayer_top_of_rank_order {G : Type*} [Group G] [Finite G]
    {d t : ℕ} (hG : Nat.card G = 2 ^ (d + t)) (hr : Group.rank G = d) :
    Nat.card (exponentTwoLayer (⊤ : Subgroup G)) = 2 ^ t := by
  have hKindex := (index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)).trans
    (congrArg (2 ^ ·) hr)
  have hc := (exponentTwoLayer (⊤ : Subgroup G)).card_mul_index
  rw [hKindex, hG, pow_add, mul_comm (2 ^ d)] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) hc

/-- Generator lifts for the central-first-layer group have normalized cyclic
coefficients with respect to a canonical basis for the alternating form. -/
theorem exists_centralSquareOnePresentation (d t : ℕ) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ (d + t)) (hr : Group.rank G = d)
    (h : HasCentralSquaresOfThirdLayerOrder 1 G) :
    Nonempty (CentralSquareOnePresentation d t G) := by
  have hp : IsPGroup 2 G := IsPGroup.of_card hG
  have hKcard := card_exponentTwoLayer_top_of_rank_order hG hr
  obtain ⟨_, ⟨eR⟩⟩ := centralSubgroup_mulEquiv_zmodFour_prod_binary h.1 hKcard h.2
  obtain ⟨e⟩ := exists_exponentTwoLayerQuotient_mulEquiv_rank hp
  rw [hr] at e
  let B := binaryC4CommutatorForm h.1 eR e
  have hdim : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := by simp
  obtain ⟨r, hr₂, b, hcanon⟩ :=
    exists_binaryAlternatingBasis d hdim B (binaryC4CommutatorForm_isAlt h.1 eR e)
  obtain ⟨x, hgen, _, hlow, hcomm⟩ := exists_generators_normalizing_c4 hp h.1 eR e b
  refine ⟨⟨hp, hr, h.1, eR, x, hgen, ⟨r, by omega⟩, hlow, ?_⟩⟩
  intro i
  have hi := hcomm i.1.1 i.1.2
  change (eR (exponentTwoCommutatorInLayer (x i.1.1) (x i.1.2))).1.toAdd =
    ((2 * (B (b i.1.1) (b i.1.2)).val : ℕ) : ZMod 4) at hi
  rw [hcanon] at hi
  exact hi

/-- Count the classes of fixed generating rank with central first layer and
third layer of order two using the canonical cyclic coefficients. -/
theorem rank_centralSquares_thirdLayerTwo_classes_le (d t : ℕ) :
    gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder 1 G) (2 ^ (d + t)) ≤
      (d + 1) * 2 ^ (d + (d + 1).choose 2 * (t - 2)) :=
  rank_centralSquares_thirdLayerTwo_classes_le_of_normalized d t (exists_centralSquareOnePresentation d t)

private theorem rank_add_two_le_of_centralSquareOne {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralSquaresOfThirdLayerOrder 1 G) : Group.rank G + 2 ≤ n := by
  let d := Group.rank G
  let t := n - d
  have hidx := index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hdvd := (exponentTwoLayer (⊤ : Subgroup G)).index_dvd_card
  rw [hidx, hG] at hdvd
  have hd : d ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd)
  have hdt : d + t = n := Nat.add_sub_of_le hd
  have hdg : Nat.card G = 2 ^ (d + t) := by rwa [hdt]
  have ht := (centralSubgroup_mulEquiv_zmodFour_prod_binary h.1
    (card_exponentTwoLayer_top_of_rank_order hdg rfl) h.2).1
  omega

private theorem rank_centralSquares_thirdLayerTwo_classes_le_effective {n d t : ℕ} (hn : 172 ≤ n)
    (hdt : d + t = n) (ht : 2 ≤ t) :
    (gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder 1 G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - 2 * n) := by
  let X := d + (d + 1).choose 2 * (t - 2)
  have hX : X ≤ d * t + d.choose 2 * (t - 2) := by
    have hmul := Nat.mul_le_mul_left d (show (t - 2) + 1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    dsimp [X]
    rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right]
    change d + (d + d.choose 2) * (t - 2) ≤ _
    rw [Nat.add_mul]
    omega
  have hcount := rank_centralSquares_thirdLayerTwo_classes_le d t
  rw [hdt] at hcount
  have hCount : gWith (fun G => Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder 1 G) (2 ^ n) ≤
      2 ^ (X + n) := hcount.trans (calc
        (d + 1) * 2 ^ X ≤ 2 ^ n * 2 ^ X := Nat.mul_le_mul_right _
          ((show d + 1 ≤ n + 1 by omega).trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))))
        _ = _ := by rw [← pow_add, Nat.add_comm])
  have hE : ((X + n : ℕ) : ℝ) ≤ higmanExponent (n + 1) - 2 * n := by
    have hb : (X + n : ℕ) + n ≤ d * t + d.choose 2 * (t - 2) + t * (t + 1) / 2 + 2 * n + 2 := by omega
    have hb' : ((X + n : ℕ) : ℝ) + n ≤
        ((d * t + d.choose 2 * (t - 2) + t * (t + 1) / 2 + 2 * n + 2 : ℕ) : ℝ) := by
      exact_mod_cast hb
    linarith only [hb', central_profile_exponent_le hn hdt ht (by decide : 2 ≤ 2)]
  calc
    _ ≤ ((2 ^ (X + n) : ℕ) : ℝ) := by exact_mod_cast hCount
    _ = (2 : ℝ) ^ ((X + n : ℕ) : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

/-- Central first layers with a third layer of order two fit one effective
upper-bound term at all generating ranks. -/
theorem central_squares_thirdLayerTwo_classes_le (n : ℕ) (hn : 172 ≤ n) :
    (gWith (HasCentralSquaresOfThirdLayerOrder 1) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  classical
  let I := {d : Fin (n + 1) // d.val + 2 ≤ n}
  let C (d : I) := classesWith (fun G => Group.rank G = d.1.val ∧
    HasCentralSquaresOfThirdLayerOrder 1 G) (2 ^ n)
  let _ (d : I) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let code (p : (d : I) × C d) := p.2.val
  have hcover : classesWith (HasCentralSquaresOfThirdLayerOrder 1) (2 ^ n) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hthird⟩, rfl⟩
    have hd := rank_add_two_le_of_centralSquareOne hG hthird
    let d : I := ⟨⟨Group.rank G, by omega⟩, hd⟩
    exact ⟨⟨d, ⟨cls G, G, ⟨hG, rfl, hthird⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith (HasCentralSquaresOfThirdLayerOrder 1) (2 ^ n) ≤ Nat.card ((p : I) × C p) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let _ : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  have hI' : Fintype.card I ≤ 2 ^ n :=
    hI.trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
  let E := higmanExponent (n + 1) - 2 * n
  let B := (2 : ℝ) ^ E
  have hC (d : I) : (Nat.card (C d) : ℝ) ≤ B := by
    have hdt : d.1.val + (n - d.1.val) = n := by have h' := d.2; omega
    have ht : 2 ≤ n - d.1.val := by have h' := d.2; omega
    exact rank_centralSquares_thirdLayerTwo_classes_le_effective hn hdt ht
  calc
    _ ≤ (Nat.card ((p : I) × C p) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (Nat.card (C d) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _d : I, B := Finset.sum_le_sum fun d _ => hC d
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hI') (by unfold B; positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) + E) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ = _ := by congr 1; dsimp [E]; ring

end Erdos1160

/-- info: 'Erdos1160.central_squares_thirdLayerTwo_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_squares_thirdLayerTwo_classes_le
