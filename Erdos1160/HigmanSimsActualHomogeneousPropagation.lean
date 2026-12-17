module

public import Erdos1160.HigmanSimsActualShiftedDefect
public import Erdos1160.HigmanSimsNormalizedHomogeneousSixTerms
public import Erdos1160.HigmanSimsRightOrdinaryBracketSkew

/-!
# Hall-Witt propagation for the actual homogeneous Sims defect
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsDefectSystem

open Subgroup

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {ξ : ℕ} (S : SimsDefectSystem G H ξ)

/-- The actual shifted operation satisfies the homogeneous Hall-Witt law. -/
theorem operation_sixTerms (hξ : 0 < ξ) :
    SimsHomogeneousSixTerms (simsRightHomogeneousBracket H) S.operation :=
  simsHomogeneousSixTerms_of_rightNormalized S.anti S.bracket hξ S.cut S.low_eq S.high_le S.next
    (fun a ha => (S.next_eq a ha).symm.le) S.square S.next_high S.lift S.lift_high S.lift_proj S.operation
    (fun _ _ hi hj x y => (S.operation_lift hi hj x y).symm)

/-- Vanishing of the actual core rows propagates to higher rows and
annihilates the first-layer defect under each core adjoint. -/
theorem operation_coreConsequences (hξ : 0 < ξ)
    (core : Set (SimsReadAddLayer H 1))
    (hcore : ∀ x ∈ core, x ∈ simsHomogeneousRowAnnihilator S.operation 1)
    (h₂ : AddSubgroup.closure {z : SimsReadAddLayer H 2 |
      ∃ x ∈ core, ∃ y ∈ core, simsRightHomogeneousBracket H 1 1 x y = z} = ⊤)
    (hstep : ∀ i, 2 ≤ i →
      AddSubgroup.closure {z : SimsReadAddLayer H (i + 1) |
        ∃ (x : SimsReadAddLayer H i), ∃ y ∈ core, simsRightHomogeneousBracket H i 1 x y = z} = ⊤) :
    (∀ i, 2 ≤ i → ∀ x : SimsReadAddLayer H i, x ∈ simsHomogeneousRowAnnihilator S.operation i) ∧
    (∀ (x y h : SimsReadAddLayer H 1), h ∈ core →
      simsRightHomogeneousBracket H 1 (2 + ξ) h (S.operation 1 1 x y) = 0) := by
  have hSix := S.operation_sixTerms hξ
  have hhigh := simsHomogeneousDefect_highRows S.operation_skew hSix core hcore h₂ hstep
  exact ⟨hhigh, fun x y h hh =>
    simsHomogeneousDefect_firstAdjoint_zero (simsRightHomogeneousBracket_skew H) S.operation_skew
      hSix (hhigh 2 le_rfl) x y h (hcore h hh)⟩

end Erdos1160.Higman.SimsDefectSystem

/--
info: 'Erdos1160.Higman.SimsDefectSystem.operation_sixTerms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsDefectSystem.operation_sixTerms

/--
info: 'Erdos1160.Higman.SimsDefectSystem.operation_coreConsequences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsDefectSystem.operation_coreConsequences
