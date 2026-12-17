module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def binaryBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem binaryBit_injective : Function.Injective binaryBit := by
  decide

/-- Two distinguished binary coordinates cut the ambient bound by four.
The first can be tested in the ambient group, and the second only needs to
be defined on the subgroup containing the fiber. -/
theorem four_mul_card_rank_one_lift_fiber_le {A : Type*} [AddCommGroup A] [Finite A]
    (Ω : AddSubgroup A) (σ : A →+ ZMod 2) (hσ : Function.Surjective σ)
    (tau : Ω →+ ZMod 2) (z : Ω) (hzσ : σ z.val = 0) (hztau : tau z = 1) (t : ZMod 2) :
    4 * Nat.card {x : Ω // σ x.val = 0 ∧ tau x = t} ≤ Nat.card A := by
  obtain ⟨y, hy⟩ := hσ 1
  let B := {x : Ω // σ x.val = 0 ∧ tau x = t}
  let TZ (b : Bool) : Ω := if b then z else 0
  let TY (b : Bool) : A := if b then y else 0
  let F (p : B × Bool × Bool) : A := (p.1.val + TZ p.2.1).val + TY p.2.2
  have hTZσ (b : Bool) : σ (TZ b).val = 0 := by
    cases b <;> simp [TZ, hzσ]
  have hTZtau (b : Bool) : tau (TZ b) = binaryBit b := by
    cases b <;> simp [TZ, binaryBit, hztau]
  have hTY (b : Bool) : σ (TY b) = binaryBit b := by
    cases b <;> simp [TY, binaryBit, hy]
  have hFσ (p : B × Bool × Bool) : σ (F p) = binaryBit p.2.2 := by
    change σ ((p.1.val.val + (TZ p.2.1).val) + TY p.2.2) = _
    rw [map_add, map_add, p.1.property.1, hTZσ, hTY, zero_add, zero_add]
  have hF : Function.Injective F := by
    intro p q h
    have hσeq := congrArg σ h
    rw [hFσ, hFσ] at hσeq
    have hj := binaryBit_injective hσeq
    have hΩ : p.1.val + TZ p.2.1 = q.1.val + TZ q.2.1 := by
      apply Subtype.ext
      change (p.1.val + TZ p.2.1).val + TY p.2.2 =
        (q.1.val + TZ q.2.1).val + TY q.2.2 at h
      rw [hj] at h
      exact add_right_cancel h
    have htaueq := congrArg tau hΩ
    rw [map_add, map_add, p.1.property.2, q.1.property.2, hTZtau, hTZtau] at htaueq
    have hi := binaryBit_injective (add_left_cancel htaueq)
    rw [hi] at hΩ
    exact Prod.ext (Subtype.ext (add_right_cancel hΩ)) (Prod.ext hi hj)
  have hcard := Nat.card_le_card_of_injective F hF
  have hbool : Nat.card Bool = 2 := by simp
  rw [Nat.card_prod, Nat.card_prod, hbool] at hcard
  simpa [B, Nat.mul_comm] using hcard

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.four_mul_card_rank_one_lift_fiber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.four_mul_card_rank_one_lift_fiber_le
