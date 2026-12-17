module

public import Erdos1160.MixedExtremeRankBudget
public import Erdos1160.MixedOddThreeRankCount

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The mixed odd-part-three groups whose binary core has high generator rank. -/
def HasHighMixedOddThreeCoreRank (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ d : ℕ, 21 * n ≤ 25 * d ∧ HasMixedOddThreeCoreRank n d G

/-- The high core ranks in the mixed odd-part-three branch fit the
Higman budget three exponents later, with an exponential saving. -/
theorem mixed_odd_three_high_core_classes_253_le (n : ℕ) (hn : 253 ≤ n) :
    (gWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 11 * n) := by
  classical
  let I := {d : Fin (n + 1) // 21 * n ≤ 25 * d.val}
  let X := classesWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6)
  let Y (i : I) := classesWith (HasMixedOddThreeCoreRank n i.val.val) (2 ^ n * 6)
  have hcover (x : X) : ∃ i : I, x.val ∈ Y i := by
    obtain ⟨G, ⟨hG, d, hd, hcore⟩, hclass⟩ := x.property
    have hdn : d ≤ n := by
      obtain ⟨_, _, P, hP, hrank⟩ := hcore
      rw [← hrank]
      exact rank_le_of_card_two_pow (P : Subgroup G).normalCore hP
    let i : I := ⟨⟨d, Nat.lt_succ_of_le hdn⟩, hd⟩
    exact ⟨i, G, ⟨hG, hcore⟩, hclass⟩
  let encode (x : X) : Σ i : I, Y i := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : Σ i : I, Y i => z.2.val) hxy)
  let : Fintype I := Fintype.ofFinite _
  let : ∀ i : I, Finite (Y i) := fun _ => (classesWith_finite _ _).to_subtype
  let B := (2 : ℝ) ^ (higmanExponent (n + 3) - 12 * n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hI : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ n := by
    have hb : Nat.card I ≤ n + 1 := by
      rw [← Nat.card_fin (n + 1)]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hb.trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
  have hY (i : I) : (Nat.card (Y i) : ℝ) ≤ B := by
    have h := mixed_odd_three_core_rank_classes_le n i.val.val
    have hcast : (Nat.card (Y i) : ℝ) ≤
        ((gWith (fun N => Group.rank N = i.val.val) (2 ^ n) *
          2 ^ (n * i.val.val + 2 * i.val.val + n) : ℕ) : ℝ) := by exact_mod_cast h
    exact hcast.trans (mixed_high_rank_budget_253_le n i.val.val hn
      (Nat.le_of_lt_succ i.val.isLt) i.property)
  calc
    _ = (Nat.card X : ℝ) := rfl
    _ ≤ (Nat.card (Σ i : I, Y i) : ℝ) := by
      exact_mod_cast Nat.card_le_card_of_injective encode hinj
    _ = ∑ i : I, (Nat.card (Y i) : ℝ) := by rw [Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hY i
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * B := mul_le_mul_of_nonneg_right hI hB
    _ = _ := by
      unfold B
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      ring

/-- The high-rank mixed count retains an exponential saving after
weighting by the binary core order. -/
theorem weighted_mixed_odd_three_high_core_classes_253_le (n : ℕ) (hn : 253 ≤ n) :
    ((2 ^ n * gWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 10 * n) := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (higmanExponent (n + 3) - 11 * n) :=
      mul_le_mul_of_nonneg_left (mixed_odd_three_high_core_classes_253_le n hn) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      ring

/-- The dyadic endpoint dominates the high-rank mixed contribution weighted
by its binary core order. -/
theorem weighted_mixed_odd_three_high_core_classes_253_le_higman (n : ℕ) (hn : 253 ≤ n) :
    2 ^ n * gWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  have h := (weighted_mixed_odd_three_high_core_classes_253_le n hn).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
      (sub_le_self _ (by positivity : 0 ≤ 10 * (n : ℝ))))
  exact_mod_cast h.trans (higman_lower_bound (by omega))

/-- The high-rank mixed count from core exponent 257. -/
theorem mixed_odd_three_high_core_classes_le (n : ℕ) (hn : 257 ≤ n) :
    (gWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 11 * n) :=
  mixed_odd_three_high_core_classes_253_le n (by omega)

/-- The weighted high-rank mixed count from core exponent 257. -/
theorem weighted_mixed_odd_three_high_core_classes_le (n : ℕ) (hn : 257 ≤ n) :
    ((2 ^ n * gWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 10 * n) :=
  weighted_mixed_odd_three_high_core_classes_253_le n (by omega)

/-- The high-rank Higman comparison from core exponent 257. -/
theorem weighted_mixed_odd_three_high_core_classes_le_higman (n : ℕ) (hn : 257 ≤ n) :
    2 ^ n * gWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) :=
  weighted_mixed_odd_three_high_core_classes_253_le_higman n (by omega)

end Erdos1160

/-- info: 'Erdos1160.weighted_mixed_odd_three_high_core_classes_253_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_odd_three_high_core_classes_253_le

/-- info: 'Erdos1160.weighted_mixed_odd_three_high_core_classes_253_le_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_odd_three_high_core_classes_253_le_higman
