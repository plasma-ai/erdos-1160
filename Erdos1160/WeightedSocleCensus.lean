module

public import Erdos1160.OuterSubgroupCubic
public import Erdos1160.RadicalFreeProductSocleProfile
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# Summing the outer subgroup estimate over simple types

Give each simple type of order `s` weight `1/s²`. With at most fifteen types
per order and `s ≥ 32`, their total weight is at most `15/31`. The geometric
sum over all positive lengths of ordered tuples is therefore at most one.
A tuple with product of orders dividing `n` has weight at least `1/n²`.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem sum_simple_weights_le (n : ℕ) :
    (∑ i ∈ Ico 31 n, (15 : ℝ) / ((i : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
  by_cases hn : 31 ≤ n
  case neg =>
    rw [Ico_eq_empty_of_le (by omega), sum_empty]
    norm_num
  calc
    _ ≤ ∑ i ∈ Ico 31 n, (-15 / ((i : ℝ) + 1) - -15 / i) := by
      apply sum_le_sum
      intro i hi
      have hi₀ : 0 < (i : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 31) (mem_Ico.mp hi).1
      field_simp
      linarith
    _ = -15 / (n : ℝ) - -15 / 31 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        sum_Ico_sub (fun i : ℕ => (-15 : ℝ) / i) hn
    _ ≤ _ := by
      rw [neg_div]
      linarith only [show 0 ≤ 15 / (n : ℝ) by positivity]

private theorem tuple_weight_le {C : Type*} [Fintype C] (w : C → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1 / 2) (n : ℕ) :
    (∑ z : (Σ j : Fin n, Fin (j.val + 1) → C), ∏ i, w (z.2 i)) ≤ 1 := by
  classical
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ j : Fin n, (1 / 2 : ℝ) ^ (j.val + 1) := by
      apply sum_le_sum
      intro j _
      have h := Fintype.prod_sum (κ := fun _ : Fin (j.val + 1) => C) (fun _ i => w i)
      rw [← h, prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hw _) hs _
    _ = 1 - (1 / 2 : ℝ) ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 1))]
      convert sum_range_sub' (fun i => (1 / 2 : ℝ) ^ i) n using 1
      · exact sum_congr rfl fun i _ => by ring
      · rw [pow_zero]
    _ ≤ _ := sub_le_self _ (by positivity)

/-- Count all products of a given family of simple types, allowing
repetitions and all possible orders of the factors. -/
theorem gWith_le_cubic_of_simple_socle_census {n : ℕ} (hn : 0 < n)
    {P A : FiniteGrp.{0} → Prop} (hSimple : ∀ H, A H → IsSimpleGroup H)
    (hNonabelian : ∀ H, A H → ¬ IsMulCommutative H)
    (hOuter : ∀ H, A H → Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H)
    (hSize : ∀ H, A H → 32 ≤ Nat.card H) (hCensus : ∀ s, gWith A s ≤ 15)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
      ∃ (k : ℕ) (F : Fin (k + 1) → FiniteGrp.{0}), (∀ i, A (F i)) ∧
        HasRadicalFreeSocleType (∀ i, F i) G) :
    (gWith P n : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ chiefCubic (n.factorization 2)
      (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n)) / 4 := by
  classical
  let J := ↥(Ico 31 n)
  let B (j : J) := classesWith A (j.val + 1)
  let : ∀ j, Finite (B j) := fun j => classesWith_finite _ _
  let : ∀ j, Fintype (B j) := fun j => Fintype.ofFinite (B j)
  let C := Σ j : J, ↥(B j)
  have hrep (c : C) : ∃ H : FiniteGrp.{0}, Nat.card H = c.1.val + 1 ∧ A H ∧ cls H = c.2.val := by
    obtain ⟨H, ⟨hs, hA⟩, he⟩ := c.2.property
    exact ⟨H, hs, hA, he⟩
  let M (c : C) := (hrep c).choose
  have hA (c : C) : A (M c) := (hrep c).choose_spec.2.1
  let w (c : C) : ℝ := 1 / (Nat.card (M c) : ℝ) ^ 2
  have hw (c : C) : 0 ≤ w c := by unfold w; positivity
  have hs : ∑ c, w c ≤ 1 / 2 := by
    refine le_trans ?_ (sum_simple_weights_le n)
    rw [Fintype.sum_sigma, ← sum_attach (Ico 31 n)]
    apply sum_le_sum
    intro j _
    have he (b : B j) : w ⟨j, b⟩ = 1 / ((j.val : ℝ) + 1) ^ 2 := by
      unfold w M
      rw [(hrep ⟨j, b⟩).choose_spec.1, Nat.cast_add, Nat.cast_one]
    simp only [he, sum_const, card_univ, nsmul_eq_mul, mul_one_div]
    have hcard : Fintype.card (B j) ≤ 15 := by
      rw [Set.fintypeCard_eq_ncard]
      exact hCensus _
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  let I := Σ j : Fin n, Fin (j.val + 1) → C
  let T (z : I) := ∀ i, M (z.2 i)
  let R (z : I) := HasRadicalFreeSocleType (T z)
  have hsum : gWith P n ≤ ∑ z : I, gWith (R z) n := by
    apply Higman.gWith_le_sum_of_order_cover R
    intro G hG hP
    obtain ⟨k, F, hF, hr, ⟨e⟩⟩ := hcover G hG hP
    have hd : (∏ i, Nat.card (F i)) ∣ n := by
      rw [← Nat.card_pi, ← Nat.card_congr e.toEquiv, ← hG]
      exact (socle G).card_subgroup_dvd_card
    have hk : k < n := by
      have ht : 2 ^ (k + 1) ≤ ∏ i, Nat.card (F i) := by
        simpa using prod_le_prod (s := univ) fun i _ =>
          (by decide : 2 ≤ 32).trans (hSize _ (hF i))
      exact lt_of_le_of_lt (Nat.le_succ k)
        (Nat.lt_two_pow_self.trans_le (ht.trans (Nat.le_of_dvd hn hd)))
    have hub (i) : Nat.card (F i) ≤ n :=
      Nat.le_of_dvd hn ((dvd_prod_of_mem (fun j => Nat.card (F j)) (mem_univ i)).trans hd)
    let j (i) : J := ⟨Nat.card (F i) - 1, mem_Ico.mpr (by
      have := hSize _ (hF i)
      have := hub i
      omega)⟩
    let c (i) : C := ⟨j i, cls (F i), F i, ⟨by
      change Nat.card (F i) = Nat.card (F i) - 1 + 1
      have := hSize _ (hF i)
      omega, hF i⟩, rfl⟩
    have hm (i) : Nonempty (F i ≃* M (c i)) :=
      (cls_eq_iff _ _).mp (hrep (c i)).choose_spec.2.2.symm
    exact ⟨⟨⟨k, hk⟩, c⟩, hr, ⟨e.trans (MulEquiv.piCongrRight fun i => (hm i).some)⟩⟩
  let D := (2 : ℝ) ^ chiefCubic (n.factorization 2) (oddOrderThreeMass n)
    (oddOrderOtherMass (oddPart n)) / 4
  have hterm (z : I) : (gWith (R z) n : ℝ) ≤ (∏ i, w (z.2 i)) * (n ^ 2 * D) := by
    by_cases hd : Nat.card (T z) ∣ n
    · let F (i) : Type := M (z.2 i)
      let : ∀ i, IsSimpleGroup (F i) := fun i => hSimple _ (hA (z.2 i))
      refine (gWith_product_socle_le_cubic F (fun i => hNonabelian _ (hA (z.2 i)))
        (fun i => hOuter _ (hA (z.2 i))) (fun i => hSize _ (hA (z.2 i)))
        (Nat.succ_pos _) hd hn).trans ?_
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (show 0 ≤ D by unfold D; positivity)
      unfold w
      rw [prod_div_distrib, prod_const_one, prod_pow, ← Nat.cast_prod, ← Nat.card_pi,
        one_div, inv_mul_eq_div]
      have ht : 0 < (Nat.card (T z) : ℝ) := by exact_mod_cast Nat.card_pos
      exact (one_le_div (by positivity : 0 < (Nat.card (T z) : ℝ) ^ 2)).mpr
        (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_dvd hn hd) 2)
    · have hz : gWith (R z) n = 0 := by
        change (classesWith _ n).ncard = 0
        rw [Set.ncard_eq_zero (classesWith_finite _ _)]
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G, ⟨hG, _, ⟨e⟩⟩, rfl⟩
        apply hd
        rw [← Nat.card_congr e.toEquiv, ← hG]
        exact (socle G).card_subgroup_dvd_card
      rw [hz, Nat.cast_zero]
      exact mul_nonneg (prod_nonneg fun _ _ => hw _) (by unfold D; positivity)
  have h := (Nat.cast_le (α := ℝ)).mpr hsum
  rw [Nat.cast_sum] at h
  refine (h.trans (sum_le_sum fun z _ => hterm z)).trans ?_
  rw [← sum_mul]
  refine (mul_le_of_le_one_left (by unfold D; positivity) (tuple_weight_le w hw hs n)).trans_eq ?_
  unfold D
  ring

end Erdos1160

/-- info: 'Erdos1160.gWith_le_cubic_of_simple_socle_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_cubic_of_simple_socle_census
