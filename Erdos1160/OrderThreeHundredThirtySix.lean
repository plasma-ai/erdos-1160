module

public import Erdos1160.OrderThreeHundredThirtySixSylow
public import Erdos1160.Order336QuotientBudget
import Erdos1160.MarkedMoverCount

/-!
# The group count at order 336

The nonfaithful Sylow action cases reduce to extension counts over smaller
orders. A faithful action is determined by a single mover in the marked
permutation model.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1160

private def HasOrder336FaithfulModel (G : FiniteGrp.{0}) : Prop :=
  Nat.card order336MarkedStabilizer = 42 ∧
    order336MarkedStabilizer ≤ MulAction.stabilizer (Perm (Fin 8)) order336MarkedPoint ∧
    ∃ y : Perm (Fin 8), y order336MarkedPoint = 0 ∧ Nonempty (G ≃* order336FaithfulModel y)

private theorem gWith_order336_faithful_model_le : gWith HasOrder336FaithfulModel 336 ≤ 120 := by
  classical
  by_cases hmark : Nat.card order336MarkedStabilizer = 42 ∧
      order336MarkedStabilizer ≤ MulAction.stabilizer (Perm (Fin 8)) order336MarkedPoint
  · refine gWith_le_of_marked_mover_models HasOrder336FaithfulModel order336MarkedStabilizer
      order336MarkedPoint 0 hmark.2 hmark.1 (by decide) ?_
    intro G _ hG
    obtain ⟨y, hy, he⟩ := hG.2.2
    refine ⟨y, hy, ?_⟩
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure]
    exact he
  · have hnone : classesWith HasOrder336FaithfulModel 336 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨_, h⟩, _⟩
      exact hmark ⟨h.1, h.2.1⟩
    change (classesWith HasOrder336FaithfulModel 336).ncard ≤ 120
    rw [hnone, Set.ncard_empty]
    decide

/-- There are at most 93,864 group classes of order 336. -/
theorem g_three_hundred_thirty_six_le_93864 : g 336 ≤ 93864 := by
  apply g_three_hundred_thirty_six_le_of_marked_and_quotient_bounds HasOrder336FaithfulModel 120
    gWith_order336_faithful_model_le
  intro G hG
  by_cases hnormal : HasNormalPrime 7 G
  · exact Or.inl hnormal
  right
  rcases order336_of_nonnormal_seven_with_marked_mover hG hnormal with h | ⟨f, h⟩
  · exact Or.inl h
  right
  let Q := FiniteGrp.of f.range
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card Q = Nat.card G at hprod
  rw [hG] at hprod
  have hext := extensionOfKernelOrder_of_quotient (E := G) f.ker
    (QuotientGroup.quotientKerEquivRange f)
  rcases h with h | h | h
  · rw [h] at hprod hext
    exact Or.inl ⟨Q, by omega, hext⟩
  · rw [h] at hprod hext
    exact Or.inr (Or.inl ⟨Q, by omega, hext⟩)
  · rw [h] at hprod hext
    exact Or.inr (Or.inr ⟨Q, by omega, hext⟩)

/-- The sharper bound also supplies the original pointwise comparison. -/
theorem g_three_hundred_thirty_six_le : g 336 ≤ 451344 :=
  g_three_hundred_thirty_six_le_93864.trans (by decide)

/-- info: 'Erdos1160.g_three_hundred_thirty_six_le_93864' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_thirty_six_le_93864

/-- info: 'Erdos1160.g_three_hundred_thirty_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_thirty_six_le

end Erdos1160
