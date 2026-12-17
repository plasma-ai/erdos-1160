module

public import Erdos1160.InductiveShortTerminal
public import Erdos1160.StrictBinaryHeavyCatalogueRemainder
import Erdos1160.FiniteTailJoinFrom256
import Erdos1160.Reduction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Ring

/-! # A strict cumulative induction using shorter terminal orders -/

public section

open Finset

namespace Erdos1160

/-- Splitting an arbitrary residual costs half its allowance. The lower-exponent
comparison supplies that half for the short canonical quotients. -/
theorem mul_sum_le_of_outside_inductiveShortTerminal {m L : ℕ} (hm : 7 ≤ m)
    (hL : (2*L)*16 ≤ 2^m) (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16)
    (S : Finset ℕ) (hS : S ⊆ Ico 1 (2^m)) (P : ℕ → FiniteGrp.{0} → Prop)
    (hrest : (2*L)*(∑ n ∈ S, gWith (fun G => P n G ∧ ¬ InductiveShortTerminalEdgeClass m n G) n) ≤
      g (2^m)) :
    L*(∑ n ∈ S, gWith (P n) n) ≤ g (2^m) := by
  classical
  let F := InductiveShortTerminalEdgeClass m
  let R (n : ℕ) (G : FiniteGrp.{0}) := P n G ∧ ¬ F n G
  have hr (n : ℕ) : gWith (P n) n ≤ gWith (R n) n + gWith (F n) n := by
    let A : Fin 2 → FiniteGrp.{0} → Prop := ![R n,F n]
    have h := Higman.gWith_le_sum_of_order_cover A (n := n) (P := P n) (by
      intro G _ hG
      by_cases hf : F n G
      · exact ⟨1,hf⟩
      · exact ⟨0,hG,hf⟩)
    simpa [A,Fin.sum_univ_two] using h
  have hh := sum_le_sum (s := S) fun n _ => hr n
  rw [sum_add_distrib] at hh
  have hf := (Nat.mul_le_mul_left (2*L) (sum_le_sum_of_subset hS (f := fun n => gWith (F n) n))).trans
    (mul_sum_inductiveShortTerminal_le hm hL hp hpower)
  change (2*L)*(∑ n ∈ S, gWith (R n) n) ≤ _ at hrest
  have hb := Nat.mul_le_mul_left (2*L) hh
  rw [Nat.mul_add] at hb
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  rw [← Nat.mul_assoc,two_mul (g (2^m))]
  exact hb.trans (Nat.add_le_add hrest hf)

/-- A family counted over all smaller orders can supply the one-in-1024
allowance on the high binary-heavy rows. -/
theorem cumulative_at_of_counted_high_family_remainders {m : ℕ} (hm : 256 ≤ m)
    (hpower : PowerUpperBound 56 16) (F : ℕ → FiniteGrp.{0} → Prop)
    (hfamily : 1024*(∑ n ∈ Ico 1 (2^m), gWith (F n) n) ≤ g (2^m))
    (hhigh : StrictHighBinaryHeavyAfterFamilyAt F m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∑ n ∈ Ico 1 (2^m), g n < g (2^m) := by
  classical
  have hsub := Nat.mul_le_mul_left 1024 (sum_le_sum_of_subset
    (filter_subset (fun n => 165 ≤ (oddPart n).log2 ∧ 5*m < 7*n.factorization 2) (Ico 1 (2^m)))
    (f := fun n => gWith (F n) n))
  have hlarge := strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders
    F hm hpower (hsub.trans hfamily) hhigh hother
  exact cumulative_at_of_powerUpperBound_56_and_large_odd_part hpower hm
    (large_odd_part_bound_at_of_strict_remainder_after_solvable_and_twenty_one hpower hm
      (strictLargeOddPartRemainderAfterPrimeCubesWithAt_of_smallPermutation hm hlarge))

/-- A proved prefix supplies the lower-exponent counts for the selected family. -/
theorem finiteCumulative_of_counted_high_family_remainders {T : ℕ} (hT : 256 ≤ T)
    (hseed : FiniteCumulative T) (hpower : PowerUpperBound 56 16)
    (F : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcount : ∀ m, 256 ≤ m → FinitePointwise m →
      1024*(∑ n ∈ Ico 1 (2^m), gWith (F m n) n) ≤ g (2^m))
    (hrest : ∀ m, T ≤ m → FiniteCumulative m →
      StrictHighBinaryHeavyAfterFamilyAt (F m) m ∧
        StrictLargeOddPartAfterProjectiveOrProductSocleAt m) (M : ℕ) :
    FiniteCumulative M := by
  induction M with
  | zero =>
    intro m _ hm
    omega
  | succ m ih =>
    intro k hk hkm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkm) with hlt | heq
    · exact ih k hk hlt
    subst k
    by_cases hsmall : m < T
    · exact hseed m hk hsmall
    have hm : T ≤ m := by omega
    obtain ⟨hhigh,hother⟩ := hrest m hm ih
    exact cumulative_at_of_counted_high_family_remainders (hT.trans hm) hpower (F m)
      (hcount m (hT.trans hm) (finitePointwise_of_finiteCumulative ih)) hhigh hother

private theorem mul_sum_inductiveShortTerminal_le_from_256 {m : ℕ} (hm : 256 ≤ m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    1024*(∑ n ∈ Ico 1 (2^m), gWith (InductiveShortTerminalEdgeClass m n) n) ≤ g (2^m) :=
  mul_sum_inductiveShortTerminal_le (by omega : 7 ≤ m)
    ((by decide : 1024*16 ≤ 2^14).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))) hp hpower

/-- At exponent m the strict high-family join uses the pointwise induction
hypothesis only at exponents strictly below m. -/
theorem cumulative_at_of_inductiveShortTerminal_remainders {m : ℕ} (hm : 256 ≤ m)
    (hprefix : FiniteCumulative m) (hpower : PowerUpperBound 56 16)
    (hhigh : StrictHighBinaryHeavyAfterFamilyAt (InductiveShortTerminalEdgeClass m) m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) :
    ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  cumulative_at_of_counted_high_family_remainders hm hpower (InductiveShortTerminalEdgeClass m)
    (mul_sum_inductiveShortTerminal_le_from_256 hm (finitePointwise_of_finiteCumulative hprefix) hpower)
    hhigh hother

/-- The induction starts at a proved prefix. The complement hypotheses can
also use that prefix at each step. -/
theorem finiteCumulative_of_inductiveShortTerminal_remainders {T : ℕ} (hT : 256 ≤ T)
    (hseed : FiniteCumulative T) (hpower : PowerUpperBound 56 16)
    (hrest : ∀ m, T ≤ m → FiniteCumulative m →
      StrictHighBinaryHeavyAfterFamilyAt (InductiveShortTerminalEdgeClass m) m ∧
        StrictLargeOddPartAfterProjectiveOrProductSocleAt m) (M : ℕ) :
    FiniteCumulative M :=
  finiteCumulative_of_counted_high_family_remainders hT hseed hpower InductiveShortTerminalEdgeClass
    (fun _ hm hp => mul_sum_inductiveShortTerminal_le_from_256 hm hp hpower) hrest M

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_of_inductiveShortTerminal_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_of_inductiveShortTerminal_remainders
