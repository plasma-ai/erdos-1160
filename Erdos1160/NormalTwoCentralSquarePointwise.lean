module

public import Erdos1160.NormalTwoQuadraticProfileBudget
public import Erdos1160.NormalTwoInvariantQuadraticCount
public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.HigmanNormalCyclicFourLower

import all Erdos1160.ClassTwoKernelRankCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NormalPrime
import Mathlib.Tactic.IntervalCases

/-!
# The normal Sylow-two branch with central elementary squares
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

private theorem central_square_rank_le_chart_count (d k : ℕ) :
    gWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d) (2 ^ (d + k)) ≤
      2 ^ (k * (d * (d + 1) / 2)) := by
  let X := classesWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d) (2 ^ (d + k))
  let C := Idx d → Fin k → ZMod 2
  have hx : X ⊆ Set.range (hclass d k) := by
    rintro _ ⟨G, ⟨hG, ⟨hc, hs⟩, hr⟩, rfl⟩
    obtain ⟨d', k', b, hb, ⟨e⟩⟩ := exists_spanning_higman_of_central_squares hc hs
    have hd : d' = d := (rank_HG_of_spans hb).symm.trans ((Group.rank_congr e).trans hr)
    subst d'
    have hk : k' = k := by
      have hcard := (card_HG b).symm.trans ((Nat.card_congr e.toEquiv).trans hG)
      have h := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hcard
      omega
    subst k'
    exact ⟨b, (cls_eq_iff _ _).2 ⟨e⟩⟩
  have hC : Nat.card C = 2 ^ (k * (d * (d + 1) / 2)) := by
    dsimp only [C]
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul,
      Nat.card_eq_fintype_card, card_idx]
  have hcount := Finite.card_range_le (hclass d k)
  change Nat.card (Set.range (hclass d k)) ≤ Nat.card C at hcount
  rw [Nat.card_coe_set_eq, hC] at hcount
  exact (Set.ncard_le_ncard hx (Set.finite_range _)).trans hcount

private theorem normal_two_central_square_small_rank_le {a d : ℕ} (ha : 14 ≤ a) (hd : d < 7) :
    1792 * gWith (HasNormalSylowTwoKernel
      (fun P => HasCentralElementarySquares P ∧ Group.rank P = d)) (3 * 2 ^ a) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 2)) := by
  let K (P : FiniteGrp.{0}) := HasCentralElementarySquares P ∧ Group.rank P = d
  have hraw := normal_sylow_two_kernel_classes_le_of_frattini K a (2 ^ (2 * d)) (by
    rintro P _ ⟨_, hr⟩
    rw [hr]
    let s := (glCard d).factorization 3
    change (3 ^ s + 1) / 2 ≤ 2 ^ (2 * d)
    have hpos : 0 < 3 ^ s := by positivity
    calc
      _ ≤ 3 ^ s := by omega
      _ ≤ 4 ^ d := (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans
        (Nat.pow_le_pow_right (by decide) (factorization_glCard_three_le d))
      _ = _ := by rw [pow_mul]; rfl)
  have hkernel : gWith K (2 ^ a) ≤ 2 ^ ((a - d) * (d * (d + 1) / 2)) := by
    simpa only [Nat.add_sub_of_le (show d ≤ a by omega)] using central_square_rank_le_chart_count d (a - d)
  have hexp : 2 * d + (a - d) * (d * (d + 1) / 2) ≤ 21 * a - 114 := by
    interval_cases d <;> simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.zero_mul,
      Nat.mul_zero, Nat.add_zero, Nat.zero_add] <;> omega
  have hcount : 1792 * gWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ≤ 2 ^ (11 + (21 * a - 114)) := by
    have h := hraw.trans (Nat.mul_le_mul_left _ hkernel)
    rw [← pow_add] at h
    rw [pow_add]
    exact Nat.mul_le_mul (by decide : 1792 ≤ 2 ^ 11) (h.trans (Nat.pow_le_pow_right Nat.two_pos hexp))
  have haR : (14 : ℝ) ≤ a := by exact_mod_cast ha
  have hbudget : ((11 + (21 * a - 114) : ℕ) : ℝ) ≤ higmanExponent (a + 2) := by
    unfold higmanExponent
    push_cast [Nat.cast_sub (show 114 ≤ 21 * a by omega)]
    have hstep := mul_nonneg (sub_nonneg.mpr haR) (sq_nonneg ((a : ℝ) - 14))
    nlinarith only [haR, sq_nonneg ((a : ℝ) - 14), hstep]
  apply hcount.trans
  have h := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbudget).trans
    (higman_lower_bound_outside_normal_cyclic_four (show 7 ≤ a + 2 by omega))
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

/-- If the order-three invariant chart count holds in each rank at least
seven, all normal Sylow-two groups with central elementary squares and
nonnormal Sylow three use at most one part in 128 of the binary groups
outside the cyclic order-four replacement. -/
theorem normal_two_central_square_pointwise_of_rank_count {a : ℕ} (ha : 14 ≤ a)
    (hcount : ∀ d ≤ a, 7 ≤ d →
      gWith (fun G => HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P ∧
        Group.rank P = d) G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
          (d + 1) * 2 ^ ((a - d) * ((d + 1).choose 2 - (2 * d - 2)))) :
    128 * gWith (fun G => HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P) G ∧
      ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 2)) := by
  classical
  let k := 3 * 2 ^ a
  let B := gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 2))
  let P (G : FiniteGrp.{0}) := HasNormalSylowTwoKernel (fun Q => HasCentralElementarySquares Q) G ∧
    ¬ HasNormalPrime 3 G
  let R (d : ℕ) (G : FiniteGrp.{0}) := HasNormalSylowTwoKernel
    (fun Q => HasCentralElementarySquares Q ∧ Group.rank Q = d) G ∧ ¬ HasNormalPrime 3 G
  let Y (d : ℕ) := gWith (R d) k
  let L := (range (a + 1)).filter (fun d => d < 7)
  let H := (range (a + 1)).filter (fun d => ¬ d < 7)
  let F (d : ℕ) := (classesWith_finite (R d) k).toFinset
  have hF (d : ℕ) : (↑(F d) : Set _) = classesWith (R d) k := Set.Finite.coe_toFinset _
  have hcov : classesWith P k ⊆ (↑((range (a + 1)).biUnion F) : Set _) := by
    rintro _ ⟨G, ⟨hG, ⟨Q, hQ, hs⟩, hthree⟩, rfl⟩
    have hQcard : Nat.card Q = 2 ^ a := (sylow_two_order_and_index_of_card_three_mul Q hG).1
    have hle : Group.rank Q ≤ a := rank_le_of_card_two_pow Q hQcard
    refine mem_coe.mpr (mem_biUnion.mpr ⟨Group.rank Q, mem_range.mpr (by omega), ?_⟩)
    change cls G ∈ (↑(F (Group.rank Q)) : Set _)
    rw [hF]
    exact ⟨G, ⟨hG, ⟨Q, hQ, hs, rfl⟩, hthree⟩, rfl⟩
  have hsum : gWith P k ≤ ∑ d ∈ range (a + 1), Y d := by
    calc
      _ ≤ (↑((range (a + 1)).biUnion F) : Set _).ncard :=
        Set.ncard_le_ncard hcov (Finset.finite_toSet _)
      _ ≤ ∑ d ∈ range (a + 1), #(F d) := by rw [Set.ncard_coe_finset]; exact card_biUnion_le
      _ = _ := by simp only [Y, gWith, ← Set.ncard_coe_finset, hF]
  have hL (d : ℕ) (hd : d ∈ L) : 256 * 7 * Y d ≤ B := by
    have hd7 := (mem_filter.mp hd).2
    have hsub : classesWith (R d) k ⊆ classesWith
        (HasNormalSylowTwoKernel (fun Q => HasCentralElementarySquares Q ∧ Group.rank Q = d)) k := by
      apply Set.image_mono
      rintro G ⟨hG, htwo, _⟩
      exact ⟨hG, htwo⟩
    exact (Nat.mul_le_mul_left _ (Set.ncard_le_ncard hsub (classesWith_finite _ _))).trans
      (normal_two_central_square_small_rank_le ha hd7)
  have hH (d : ℕ) (hd : d ∈ H) : 256 * (a + 1) * Y d ≤ B := by
    have hda : d ≤ a := by
      have := mem_range.mp (mem_filter.mp hd).1
      omega
    have h7 : 7 ≤ d := by simpa only [not_lt] using (mem_filter.mp hd).2
    let E := (a - d) * ((d + 1).choose 2 - (2 * d - 2))
    have hY : Y d ≤ (a + 1) * 2 ^ E := (hcount d hda h7).trans
      (Nat.mul_le_mul_right _ (by omega))
    have hreal := (ternary_quadratic_profile_budget_256 ha h7 (Nat.add_sub_of_le hda)).trans
      (higman_lower_bound_outside_normal_cyclic_four (show 7 ≤ a + 2 by omega))
    rw [Real.rpow_natCast] at hreal
    have hR : 256 * ((a + 1) ^ 2 * 2 ^ E) ≤ B := by
      apply Nat.cast_le (α := ℝ).mp
      push_cast [E, B]
      simpa only [mul_assoc] using hreal
    calc
      _ ≤ 256 * (a + 1) * ((a + 1) * 2 ^ E) := Nat.mul_le_mul_left _ hY
      _ = 256 * ((a + 1) ^ 2 * 2 ^ E) := by ring
      _ ≤ _ := hR
  have hfilter (S : Finset ℕ) (t : ℕ) (ht : 0 < t) (hc : S.card ≤ t)
      (hS : ∀ d ∈ S, 256 * t * Y d ≤ B) : 256 * (∑ d ∈ S, Y d) ≤ B := by
    apply Nat.le_of_mul_le_mul_left (c := t) _ ht
    rw [← mul_assoc, mul_comm t 256, mul_sum]
    calc
      _ ≤ ∑ _ ∈ S, B := sum_le_sum hS
      _ = S.card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hcardL : L.card ≤ 7 := by
    rw [← card_range 7]
    exact card_le_card (fun d hd => mem_range.mpr (mem_filter.mp hd).2)
  have hcardH : H.card ≤ a + 1 := (card_filter_le _ _).trans_eq (card_range _)
  have hsumL := hfilter L 7 (by decide) hcardL hL
  have hsumH := hfilter H (a + 1) (Nat.succ_pos _) hcardH hH
  rw [← sum_filter_add_sum_filter_not (range (a + 1)) (fun d => d < 7) Y] at hsum
  change gWith P k ≤ (∑ d ∈ L, Y d) + ∑ d ∈ H, Y d at hsum
  change 128 * gWith P k ≤ B
  omega

/-- For every binary exponent at least fourteen, the central elementary
square branch with normal Sylow two and nonnormal Sylow three uses at most one part in 128 of
the binary groups outside the cyclic order-four replacement. -/
theorem normal_two_central_square_pointwise {a : ℕ} (ha : 14 ≤ a) :
    128 * gWith (fun G => HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P) G ∧
      ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 2)) :=
  normal_two_central_square_pointwise_of_rank_count ha fun _ hda h7 =>
    Higman.normal_sylow_two_central_elementary_nonnormal_three_rank_le h7 hda

end Erdos1160

/-- info: 'Erdos1160.normal_two_central_square_pointwise_of_rank_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_central_square_pointwise_of_rank_count

/-- info: 'Erdos1160.normal_two_central_square_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_central_square_pointwise
