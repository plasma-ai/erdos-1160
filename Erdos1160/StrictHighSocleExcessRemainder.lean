module

public import Erdos1160.CollectiveSocleCensus
public import Erdos1160.HighSocleExcessTail
public import Erdos1160.StrictBinaryHeavyCatalogueRemainder

import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The strict high remainder after the collective and affordable socle counts -/

public section

open Finset

namespace Erdos1160

/-- A high row admits the catalogue, a collective socle, or either affordable small-core quotient. -/
def highBinaryHeavySocleExcessClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  highBinaryHeavyCatalogueClass n G ∨
    HasSolvableRadicalQuotientIn (HasCollectiveRankSocle a) G ∨
    HasSmallCoreWithRadicalQuotientIn (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus
      (highSocleExcessBits (n.factorization 2) m)) n G ∨
    HasSmallCoreWithRadicalQuotientIn (HasAffordableTerminalOrder
      (highSocleExcessBits (n.factorization 2) m)) n G

private theorem high_row_budget {m : ℕ} (hm : 256 ≤ m) : 8192 * 16 ≤ 2 ^ m :=
  (show 2 ^ 17 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))

private theorem high_row_power_cutoff (m : ℕ) : 56 ≤ max 417 (5 * m / 7 + 2) :=
  (by decide : 56 ≤ 417).trans (le_max_left _ _)

private theorem mul_sum_high_socle_union_le (a : ℕ → ℕ) {m : ℕ} (hm : 256 ≤ m)
    (hpower : PowerUpperBound 56 16) (C D : ℕ → FiniteGrp.{0} → Prop)
    (hC : 8192 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (C n) n) ≤ g (2 ^ m))
    (hD : 8192 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (D n) n) ≤ g (2 ^ m)) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (fun G => highBinaryHeavyCatalogueClass n G ∨
        HasSolvableRadicalQuotientIn (HasCollectiveRankSocle a) G ∨ C n G ∨ D n G) n) ≤ g (2 ^ m) := by
  classical
  let s := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  let A := highBinaryHeavyCatalogueClass
  let B := HasSolvableRadicalQuotientIn (HasCollectiveRankSocle a)
  let F (n : ℕ) (G : FiniteGrp.{0}) := A n G ∨ B G ∨ C n G ∨ D n G
  change 8192 * (∑ n ∈ s, gWith (C n) n) ≤ g (2 ^ m) at hC
  change 8192 * (∑ n ∈ s, gWith (D n) n) ≤ g (2 ^ m) at hD
  have hrow (n : ℕ) : gWith (F n) n ≤
      gWith (A n) n + gWith B n + gWith (C n) n + gWith (D n) n := by
    let X : Fin 4 → FiniteGrp.{0} → Prop := ![A n, B, C n, D n]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n) (P := F n) (by
      rintro _ _ (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩)
    rw [Fin.sum_univ_four] at hh
    exact hh
  have hA : 2048 * (∑ n ∈ s, gWith (A n) n) ≤ g (2 ^ m) :=
    mul_sum_high_binary_heavy_catalogue_le_of_budget (L := 2048) hpower (high_row_power_cutoff m) (high_row_budget hm)
  have hB : 8192 * (∑ n ∈ s, gWith B n) ≤ g (2 ^ m) :=
    mul_sum_high_binary_heavy_collective_rank_socle_le a hpower (high_row_power_cutoff m) (high_row_budget hm)
  have hs := sum_le_sum (s := s) fun n _ => hrow n
  simp only [sum_add_distrib] at hs
  change 1024 * (∑ n ∈ s, gWith (F n) n) ≤ g (2 ^ m)
  omega

/-- The four catalogue families and three further families use seven shares of one part in 8192. -/
theorem mul_sum_high_binary_heavy_socle_excess_le (a : ℕ → ℕ) {m : ℕ} (hm : 256 ≤ m)
    (hpower : PowerUpperBound 56 16) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavySocleExcessClass a m n) n) ≤ g (2 ^ m) :=
  mul_sum_high_socle_union_le a hm hpower _ _
    (mul_sum_high_socle_excess_normalizer_profiles_le hpower (high_row_power_cutoff m) (high_row_budget hm))
    (mul_sum_high_socle_excess_regular_orders_le hpower (high_row_power_cutoff m) (high_row_budget hm))

/-- A high row admits the catalogue, a collective socle, or either affordable quotient at the dyadic cutoff. -/
def highBinaryHeavyWideCoreClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  highBinaryHeavyCatalogueClass n G ∨
    HasSolvableRadicalQuotientIn (HasCollectiveRankSocle a) G ∨
    HasBoundedCoreWithRadicalQuotientIn (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus
      (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m) G ∨
    HasBoundedCoreWithRadicalQuotientIn (HasAffordableTerminalOrder
      (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m) G

theorem highBinaryHeavyWideCoreClass_of_socle_excess {a : ℕ → ℕ} {m n : ℕ} {G : FiniteGrp.{0}}
    (hn : 0 < n) (hnm : n < 2 ^ m) (h : highBinaryHeavySocleExcessClass a m n G) :
    highBinaryHeavyWideCoreClass a m n G := by
  have hU := small_core_cutoff_le_highSocleCoreCutoff (odd_oddPart hn.ne').pos
    ((two_pow_mul_oddPart n).trans_lt hnm)
  rcases h with h | h | ⟨⟨P, hP⟩, h⟩ | ⟨⟨P, hP⟩, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨P, hP.trans hU⟩, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨P, hP.trans hU⟩, h⟩))

/-- The four catalogue families and three further families use seven shares of one part in 8192. -/
theorem mul_sum_high_binary_heavy_wide_core_le (a : ℕ → ℕ) {m : ℕ} (hm : 256 ≤ m)
    (hpower : PowerUpperBound 56 16) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavyWideCoreClass a m n) n) ≤ g (2 ^ m) :=
  mul_sum_high_socle_union_le a hm hpower _ _
    (mul_sum_wide_core_socle_normalizer_profiles_le hpower (high_row_power_cutoff m) (high_row_budget hm))
    (mul_sum_wide_core_socle_regular_orders_le hpower (high_row_power_cutoff m) (high_row_budget hm))

/-- The remaining high-row count is taken on exactly the original strict orders and classes. -/
@[expose] def StrictHighBinaryHeavyAfterSocleExcessAt (a : ℕ → ℕ) (m : ℕ) : Prop :=
  StrictHighBinaryHeavyAfterFamilyAt (highBinaryHeavySocleExcessClass a m) m

/-- The two quotient branches use the full row-dependent core cutoff. -/
@[expose] def StrictHighBinaryHeavyAfterWideCoreAt (a : ℕ → ℕ) (m : ℕ) : Prop :=
  StrictHighBinaryHeavyAfterFamilyAt (highBinaryHeavyWideCoreClass a m) m

end Erdos1160

/-- info: 'Erdos1160.mul_sum_high_binary_heavy_socle_excess_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_high_binary_heavy_socle_excess_le
