module

public import Erdos1160.MixedExtremeRankBudget
public import Erdos1160.MixedOddThreeRankCount

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The mixed odd-part-three groups whose binary core has a low or high generator rank. -/
def HasExtremeMixedOddThreeCoreRank (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ d : ℕ, MixedOddThreeTailRank n d ∧ HasMixedOddThreeCoreRank n d G

/-- The extreme core ranks in the mixed odd-part-three branch fit the
Higman budget three exponents later, with an exponential saving. -/
theorem mixed_odd_three_extreme_core_classes_le (n : ℕ) (hn : 512 ≤ n) :
    (gWith (HasExtremeMixedOddThreeCoreRank n) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - n) := by
  classical
  let I := {d : Fin (n + 1) // MixedOddThreeTailRank n d.val}
  let X := classesWith (HasExtremeMixedOddThreeCoreRank n) (2 ^ n * 6)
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
  let B := (2 : ℝ) ^ (higmanExponent (n + 3) - 2 * n)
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
    exact hcast.trans (mixed_extreme_rank_budget_le n i.val.val hn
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

/-- The group count at the next dyadic endpoint dominates the extreme-rank mixed
family even after weighting by the binary kernel order. -/
theorem weighted_mixed_odd_three_extreme_core_classes_le (n : ℕ) (hn : 512 ≤ n) :
    2 ^ n * gWith (HasExtremeMixedOddThreeCoreRank n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  have h : (2 : ℝ) ^ n * (gWith (HasExtremeMixedOddThreeCoreRank n) (2 ^ n * 6) : ℝ) ≤
      (g (2 ^ (n + 3)) : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (higmanExponent (n + 3) - n) :=
        mul_le_mul_of_nonneg_left (mixed_odd_three_extreme_core_classes_le n hn) (by positivity)
      _ = (2 : ℝ) ^ higmanExponent (n + 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast h

end Erdos1160

/-- info: 'Erdos1160.weighted_mixed_odd_three_extreme_core_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_odd_three_extreme_core_classes_le
