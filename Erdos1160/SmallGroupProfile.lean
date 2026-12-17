module

public import Erdos1160.Classes

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

/-!
# Element profiles for finite group witnesses

The orders, square fibers, and centralizing elements in two characteristic
sets give isomorphism invariants. The profile is constant on conjugacy
classes, so one representative and its multiplicity suffice.
-/

@[expose] public section

namespace Erdos1160

/-- Invariants of an element using the square map and commutation. -/
structure SmallGroupElementProfile where
  order : ℕ
  squareRoots : ℕ
  central : Bool
  commutingInvolutions : ℕ
  commutingSquares : ℕ
  deriving DecidableEq

open Classical in
/-- The local profile used to distinguish finite group witnesses. -/
noncomputable def smallGroupElementProfile {G : Type*} [Group G] (x : G) :
    SmallGroupElementProfile where
  order := orderOf x
  squareRoots := Nat.card {y : G // y * y = x}
  central := decide (∀ y : G, Commute x y)
  commutingInvolutions := Nat.card {y : G // y * y = 1 ∧ Commute x y}
  commutingSquares := Nat.card {y : G // (∃ z : G, z * z = y) ∧ Commute x y}

open Classical in
theorem smallGroupElementProfile_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) :
    smallGroupElementProfile (e x) = smallGroupElementProfile x := by
  have hsq (y z : G) : e y * e y = e z ↔ y * y = z := by
    rw [← map_mul, e.injective.eq_iff]
  have hcomm (y : G) : Commute (e x) (e y) ↔ Commute x y := by
    change e x * e y = e y * e x ↔ x * y = y * x
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  have hcenter : (∀ y : H, Commute (e x) y) ↔ ∀ y : G, Commute x y := by
    constructor
    · exact fun h y => (hcomm y).mp (h (e y))
    · intro h y
      obtain ⟨z, rfl⟩ := e.surjective y
      exact (hcomm z).mpr (h z)
  have hroot : Nat.card {y : H // y * y = e x} = Nat.card {y : G // y * y = x} :=
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun y => (hsq y x).symm)).symm
  have hI : Nat.card {y : H // y * y = 1 ∧ Commute (e x) y} =
      Nat.card {y : G // y * y = 1 ∧ Commute x y} := by
    symm
    apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro y
    change (y * y = 1 ∧ Commute x y) ↔ (e y * e y = 1 ∧ Commute (e x) (e y))
    rw [← e.map_one, hsq y 1, hcomm]
  have hS : Nat.card {y : H // (∃ z : H, z * z = y) ∧ Commute (e x) y} =
      Nat.card {y : G // (∃ z : G, z * z = y) ∧ Commute x y} := by
    symm
    apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro y
    change ((∃ z : G, z * z = y) ∧ Commute x y) ↔
      ((∃ z : H, z * z = e y) ∧ Commute (e x) (e y))
    refine and_congr ?_ (hcomm y).symm
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨e z, (hsq z y).mpr hz⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := e.surjective z
      exact ⟨w, (hsq w y).mp hz⟩
  have hd : decide (∀ y : H, Commute (e x) y) = decide (∀ y : G, Commute x y) := by
    by_cases h : ∀ y : G, Commute x y
    · simp [h, hcenter.mpr h]
    · have he : ¬ ∀ y : H, Commute (e x) y := fun he => h (hcenter.mp he)
      simp [h, he]
  simp only [smallGroupElementProfile, e.orderOf_eq, hroot, hd, hI, hS]

/-- The local profile is constant under inner automorphisms. -/
theorem smallGroupElementProfile_conj {G : Type*} [Group G] (x u : G) :
    smallGroupElementProfile (u * x * u⁻¹) = smallGroupElementProfile x :=
  smallGroupElementProfile_map (MulAut.conj u) x

/-- The multiset of element profiles of a finite group. -/
noncomputable def smallGroupProfile (G : Type*) [Group G] [Fintype G] :
    Multiset SmallGroupElementProfile :=
  (Finset.univ : Finset G).val.map smallGroupElementProfile

theorem smallGroupProfile_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) : smallGroupProfile G = smallGroupProfile H := by
  unfold smallGroupProfile
  rw [← Multiset.map_univ_val_equiv e.toEquiv, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  exact (smallGroupElementProfile_map e x).symm

end Erdos1160

/-- info: 'Erdos1160.smallGroupProfile_eq_of_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.smallGroupProfile_eq_of_mulEquiv
