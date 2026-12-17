module

public import Erdos1160.FiniteDyadicExtremeRanks

/-!
# The strict dyadic targets from the middle generating ranks
-/

@[expose] public section

namespace Erdos1160

/-- The open middle interval between the two extreme generating-rank families. -/
def StrictDyadicMiddleRank (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  n < 6 * Group.rank G ∧ 6 * Group.rank G < 5 * n

private theorem g_two_pow_le_extreme_add_middle (n : ℕ) :
    g (2 ^ n) ≤ gWith (fun G => 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) (2 ^ n) +
      gWith (StrictDyadicMiddleRank n) (2 ^ n) := by
  apply le_trans _ (Set.ncard_union_le _ _)
  apply Set.ncard_le_ncard _ ((classesWith_finite _ _).union (classesWith_finite _ _))
  rintro _ ⟨G, hG, rfl⟩
  by_cases h : 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G
  · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
  · exact Or.inr ⟨G, ⟨hG, by unfold StrictDyadicMiddleRank; omega⟩, rfl⟩

/-- A middle-rank subtotal of fifteen Higman terms suffices for the strict power
bound at every exponent from 55 onward. -/
theorem powerUpperBound_56_16_of_strict_middle
    (h : ∀ n, 55 ≤ n → (gWith (StrictDyadicMiddleRank n) (2 ^ n) : ℝ) ≤
      15 * (2 : ℝ) ^ (higmanExponent (n + 1) - n)) : PowerUpperBound 56 16 := by
  intro n hn
  have hlo : 55 ≤ n := by omega
  have hc : (g (2 ^ n) : ℝ) ≤
      gWith (fun G => 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) (2 ^ n) +
      gWith (StrictDyadicMiddleRank n) (2 ^ n) := by
    exact_mod_cast g_two_pow_le_extreme_add_middle n
  have he := extreme_rank_two_group_classes_le_of_fifty_five n hlo
  have hm := h n hlo
  norm_num only [Nat.cast_ofNat] at *
  linarith

/-- In the eight quarter-bit rows preceding exponent 55, only the middle-rank
subtotal remains after charging the verified extreme-rank contribution. -/
theorem twoGroupCountsBelow_55_of_strict_middle
    (h : ∀ n, 47 ≤ n → n < 55 → gWith (StrictDyadicMiddleRank n) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 1)) : TwoGroupCountsBelow 55 := by
  intro n hlo _ hhi
  have he := finite_dyadic_extreme_ranks_le hlo (show n < 64 by omega)
  have hbit : 1 ≤ twoGroupBound n / 4 := by
    have hc : ∀ i : Fin 8, 1 ≤ twoGroupBound (47 + i.val) / 4 := by decide +kernel
    have h' := hc ⟨n - 47, by omega⟩
    rwa [show 47 + (n - 47) = n by omega] at h'
  have hG := (g_two_pow_le_extreme_add_middle n).trans (Nat.add_le_add he (h n hlo hhi))
  rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel hbit] at hG
  calc
    _ ≤ (2 ^ (twoGroupBound n / 4)) ^ 4 := Nat.pow_le_pow_left hG _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 4)

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_56_16_of_strict_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_16_of_strict_middle

/-- info: 'Erdos1160.twoGroupCountsBelow_55_of_strict_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_55_of_strict_middle
