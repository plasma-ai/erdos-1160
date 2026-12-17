module

public import Erdos1160.HigmanSimsHomogeneousPropagation

import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Checking the core rows on homogeneous marks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {L : ℕ → Type*} [∀ i, AddCommGroup (L i)]

/-- Vanishing on each core mark against the marked generators of every
positive layer gives the full row condition on the additive core. -/
theorem simsHomogeneous_coreRows_of_marks {ξ : ℕ} (D : SimsHomogeneousOperation L ξ)
    (core : Set (L 1)) (marks : ∀ j, Set (L j))
    (hmarks : ∀ j, 0 < j → AddSubgroup.closure (marks j) = ⊤)
    (hread : ∀ x ∈ core, ∀ j, 0 < j → ∀ y ∈ marks j, D 1 j x y = 0) :
    AddSubgroup.closure core ≤ simsHomogeneousRowAnnihilator D 1 := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change ∀ j, 0 < j → ∀ y : L j, D 1 j x y = 0
  intro j hj y
  have hle : AddSubgroup.closure (marks j) ≤ (D 1 j x).ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    exact AddMonoidHom.mem_ker.mpr (hread x hx j hj z hz)
  rw [hmarks j hj] at hle
  exact AddMonoidHom.mem_ker.mp (hle (AddSubgroup.mem_top y))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsHomogeneous_coreRows_of_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsHomogeneous_coreRows_of_marks
