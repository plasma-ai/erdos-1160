module

public import Erdos1160.AlternatingProductSocleCount
public import Erdos1160.AlternatingRankTwoBinaryComponent
public import Erdos1160.SolvableChiefPointwise
public import Erdos1160.WeightedSocleCensus
import Erdos1160.FifteenThirtySolvable
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.SolvableChiefPointwise

/-!
# Pointwise comparisons from simple group counts

It suffices to count the simple types at divisors of the order and bound
their outer automorphism groups. The alternating groups meet both bounds
without any assumption on a classification of simple groups.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem simple_card_ge_thirty_two (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (ha : ¬ IsMulCommutative H) : 32 ≤ Nat.card H := by
  by_contra! h
  have hf : ∀ n : Fin 32, n.val.primeFactors.card ≤ 2 ∨ n.val = 30 := by decide +kernel
  apply ha
  apply isMulCommutative_iff.mpr
  apply IsSimpleGroup.comm_iff_isSolvable.mpr
  rcases hf ⟨Nat.card H, h⟩ with ht | ht
  · exact isSolvable_of_primeFactors_card_le_two H ht
  · exact isSolvable_of_card_fifteen_or_thirty (Or.inr ht)

private theorem card_outer_le_of_simple_rank_two (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (ha : ¬ IsMulCommutative H) (hr : Group.rank H ≤ 2) :
    Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H :=
  card_outer_le_of_center_eq_bot_of_rank_le_two
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center H)).resolve_right
      (fun h => ha (Subgroup.center_eq_top_iff.mp h))) hr

/-- Two generators and at most fifteen nonabelian simple types per order
suffice. Both conditions are local to divisors of the given order. -/
theorem g_le_log_cubic_of_simple_census {n : ℕ} (hn : 0 < n)
    (hr : ∀ H : FiniteGrp.{0}, Nat.card H ∣ n → IsSimpleGroup H → ¬ IsMulCommutative H →
      Group.rank H ≤ 2)
    (hc : ∀ s, s ∣ n → gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ 15) :
    (g n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 n +
      chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
  let A (H : FiniteGrp.{0}) := Nat.card H ∣ n ∧ IsSimpleGroup H ∧ ¬ IsMulCommutative H
  have hOuter (H) (h : A H) : Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H := by
    let : IsSimpleGroup H := h.2.1
    exact card_outer_le_of_simple_rank_two H h.2.2 (hr H h.1 h.2.1 h.2.2)
  have hSize (H) (h : A H) : 32 ≤ Nat.card H := by
    let : IsSimpleGroup H := h.2.1
    exact simple_card_ge_thirty_two H h.2.2
  have hCensus (s) : gWith A s ≤ 15 := by
    by_cases hd : s ∣ n
    · exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans (hc s hd)
    · have he : classesWith A s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨H, ⟨hH, hd', _⟩, rfl⟩
        exact hd (hH ▸ hd')
      change (classesWith A s).ncard ≤ _
      rw [he, Set.ncard_empty]
      decide
  have h : (gWith (HasSolvableRadicalQuotientIn (fun _ => True)) n : ℝ) ≤
      (2 : ℝ) ^ (2 * Real.logb 2 n +
        chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
    apply radical_quotient_count_le_log_cubic _ (fun _ _ _ => Iff.rfl) hn
    intro d hd h₁
    apply gWith_le_cubic_of_simple_socle_census (by omega : 0 < d)
      (fun _ h => h.2.1) (fun _ h => h.2.2) hOuter hSize hCensus
    rintro G hG ⟨hR, _⟩
    have hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥ := by
      intro H hnormal hsolvable
      have ht := le_solvableRadical H
      rw [hR] at ht
      exact le_bot_iff.mp ht
    obtain ⟨k, s, hzero, _, _, hprod, F, hF, hT⟩ :=
      exists_nonabelian_simple_socle_profile G hrad
    cases k with
    | zero =>
      have := hzero.mp rfl
      omega
    | succ k =>
      refine ⟨k, F, fun i => ⟨?_, (hF i).2⟩, hT⟩
      rw [(hF i).1]
      exact ((dvd_prod_of_mem s (mem_univ i)).trans hprod).trans (hG ▸ hd)
  simpa only [gWith, HasSolvableRadicalQuotientIn, and_true, g] using h

/-- The simple group hypotheses give the full comparison in the binary ranges. -/
theorem pointwise_of_simple_census {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m)
    (hr : ∀ H : FiniteGrp.{0}, Nat.card H ∣ n → IsSimpleGroup H → ¬ IsMulCommutative H →
      Group.rank H ≤ 2)
    (hc : ∀ s, s ∣ n → gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ 15) :
    g n ≤ g (2 ^ m) := by
  have ht : gWith (fun _ => True) n ≤ g (2 ^ m) := by
    apply pointwise_of_log_cubic _ hn hnm hm ha hs
    simpa only [gWith, and_true, g] using g_le_log_cubic_of_simple_census hn hr hc
  simpa only [gWith, and_true, g] using ht

/-- The radical quotient is small or its socle is a product of alternating
simple groups. The isomorphism makes the condition independent of the model. -/
def SmallOrAlternatingSocle (G : FiniteGrp.{0}) : Prop :=
  Nat.card G ≤ 1024 ∨ ∃ H : FiniteGrp.{0}, Nonempty (G ≃* H) ∧ HasAlternatingProductSocle H

private theorem smallOrAlternatingSocle_congr {E F : FiniteGrp.{0}} (e : E ≃* F)
    (h : SmallOrAlternatingSocle E) : SmallOrAlternatingSocle F := by
  rcases h with h | ⟨H, ⟨f⟩, hH⟩
  · exact Or.inl ((Nat.card_congr e.toEquiv) ▸ h)
  · exact Or.inr ⟨H, ⟨e.symm.trans f⟩, hH⟩

/-- No simple group census is needed for alternating socle factors. -/
theorem alternating_socle_pointwise {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m) :
    gWith (HasSolvableRadicalQuotientIn SmallOrAlternatingSocle) n ≤ g (2 ^ m) := by
  apply pointwise_of_log_cubic _ hn hnm hm ha hs
  apply radical_quotient_count_le_of_large_orders _ (fun _ _ e =>
    ⟨smallOrAlternatingSocle_congr e, smallOrAlternatingSocle_congr e.symm⟩) hn
  intro d _ h₁ _
  have hsub : classesWith (fun G => solvableRadical G = ⊥ ∧ SmallOrAlternatingSocle G) d ⊆
      classesWith HasAlternatingProductSocle d := by
    rintro _ ⟨G, ⟨hG, _, h | ⟨H, ⟨e⟩, hH⟩⟩, rfl⟩
    · omega
    · exact ⟨H, ⟨(Nat.card_congr e.toEquiv).symm.trans hG, hH⟩, (cls_eq_iff _ _).mpr ⟨e.symm⟩⟩
  refine le_trans (b := (gWith HasAlternatingProductSocle d : ℝ))
    (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (classesWith_finite _ _))) ?_
  apply gWith_le_cubic_of_simple_socle_census (by omega : 0 < d)
    (fun _ => isSimpleGroup_of_alternating_simple_type)
    (fun _ => not_isMulCommutative_of_alternating_simple_type) _
    (fun _ h => (by decide : 32 ≤ 60).trans (card_ge_sixty_of_alternating_simple_type h))
    (fun s => (gWith_alternating_simple_type_le_one s).trans (by decide))
  · rintro G _ ⟨k, s, F, hF, hT⟩
    exact ⟨k, F, fun i => (hF i).2, hT⟩
  · intro H h
    let : IsSimpleGroup H := isSimpleGroup_of_alternating_simple_type h
    apply card_outer_le_of_simple_rank_two H (not_isMulCommutative_of_alternating_simple_type h)
    obtain ⟨d, hd, ⟨e⟩⟩ := h
    exact (Group.rank_congr e).le.trans (rank_alternating_fin_le_two hd)

end Erdos1160

/-- info: 'Erdos1160.g_le_log_cubic_of_simple_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_log_cubic_of_simple_census

/-- info: 'Erdos1160.pointwise_of_simple_census' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_simple_census

/-- info: 'Erdos1160.alternating_socle_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.alternating_socle_pointwise
