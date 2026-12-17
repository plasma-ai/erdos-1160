module

public import Erdos1160.BinaryPermutationProfile
public import Erdos1160.BinaryPermutationSquareProfile

/-!
# Computable local profiles of triangular charts

The checked square table supplies orders and square fibers. A finite
list of involutions and a finite square image supply the two remaining
counts of commuting elements.
-/

@[expose] public section

open Finset

namespace Erdos1160.BinaryPermutationChart

variable {n : ℕ}

/-- Points whose square is the origin, including the origin itself. -/
def involutionPoints (n : ℕ) (squares : ℕ) : Finset (Point n) :=
  univ.filter fun y => entry n squares y = origin n

/-- The image of the square table. -/
def squareImagePoints (n : ℕ) (squares : ℕ) : Finset (Point n) :=
  univ.image (entry n squares)

/-- The computable profile, evaluated on the supplied characteristic sets. -/
def computeProfile (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (squares : ℕ) (involutions squareImage : Finset (Point n)) (x : Point n) :
    SmallGroupElementProfile where
  order := 2 ^ squareOrderExponent squares n x
  squareRoots := squareRootCount squares x
  central := decide (∀ j : Fin n,
    c.mulPoint h x (c.generatorPoint h j) = c.mulPoint h (c.generatorPoint h j) x)
  commutingInvolutions := (involutions.filter fun y => c.mulPoint h x y = c.mulPoint h y x).card
  commutingSquares := (squareImage.filter fun y => c.mulPoint h x y = c.mulPoint h y x).card

open Classical in
/-- The computation agrees with the isomorphism-invariant profile. -/
theorem computeProfile_eq (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (squares : ℕ) (hd : c.DiagonalChecked h squares)
    (involutions squareImage : Finset (Point n))
    (hi : involutions = involutionPoints n squares)
    (him : squareImage = squareImagePoints n squares) (x : Point n) :
    letI := c.group h hsq hc ho
    c.computeProfile h squares involutions squareImage x = smallGroupElementProfile x := by
  let _ := c.group h hsq hc ho
  have he := c.central_iff_generator_commutes h hsq hc ho x
  have hcenter :
      decide (∀ j : Fin n,
        c.mulPoint h x (c.generatorPoint h j) = c.mulPoint h (c.generatorPoint h j) x) =
      decide (∀ y : Point n, Commute x y) := by
    by_cases hcent : ∀ y : Point n, Commute x y
    · simp [hcent, he.mp hcent]
    · have hneg : ¬ ∀ j : Fin n,
          c.mulPoint h x (c.generatorPoint h j) = c.mulPoint h (c.generatorPoint h j) x :=
        fun hgen => hcent (he.mpr hgen)
      simp [hneg, hcent]
  have hI : (involutions.filter fun y => c.mulPoint h x y = c.mulPoint h y x).card =
      Nat.card {y : Point n // y * y = 1 ∧ Commute x y} := by
    rw [hi, involutionPoints, Finset.filter_filter]
    exact (c.card_commuting_involutions_eq h hsq hc ho squares hd x).symm
  have hS : (squareImage.filter fun y => c.mulPoint h x y = c.mulPoint h y x).card =
      Nat.card {y : Point n // (∃ z : Point n, z * z = y) ∧ Commute x y} := by
    have hmem (y : Point n) : y ∈ squareImage ↔ ∃ z : Point n, z * z = y := by
      rw [him, squareImagePoints, mem_image]
      simp only [mem_univ, true_and, hd, c.mul_eq_mulPoint h hsq hc ho]
    have hs :
        (squareImage.filter fun y => c.mulPoint h x y = c.mulPoint h y x) =
          univ.filter (fun y : Point n => (∃ z : Point n, z * z = y) ∧ Commute x y) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, hmem, Commute, SemiconjBy,
        c.mul_eq_mulPoint h hsq hc ho]
    rw [hs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have ho' := c.orderOf_eq_two_pow_squareOrderExponent h hsq hc ho squares hd x
  have hr := c.squareRootCount_eq_natCard h hsq hc ho squares hd x
  simp only [computeProfile, smallGroupElementProfile, ← ho', hr, hcenter, hI, hS]
  congr 1
  by_cases hcent : ∀ y : Point n, Commute x y <;> simp [hcent]

/-- Conjugators reduce the computation to the points in the chosen image.
The multiplicities remain those of the representative map. -/
theorem groupProfile_eq_computed (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (squares : ℕ) (hd : c.DiagonalChecked h squares)
    (involutions squareImage : Finset (Point n))
    (hi : involutions = involutionPoints n squares)
    (him : squareImage = squareImagePoints n squares) (rep conjugator : Point n → Point n)
    (hconj : ∀ x, c.mulPoint h (conjugator x) (rep x) = c.mulPoint h x (conjugator x)) :
    letI := c.group h hsq hc ho
    smallGroupProfile (Point n) =
      (univ : Finset (Point n)).val.map
        (fun x => c.computeProfile h squares involutions squareImage (rep x)) := by
  let _ := c.group h hsq hc ho
  rw [smallGroupProfile]
  apply Multiset.map_congr rfl
  intro x _
  have hx := hconj x
  rw [← c.mul_eq_mulPoint h hsq hc ho, ← c.mul_eq_mulPoint h hsq hc ho] at hx
  have he : conjugator x * rep x * (conjugator x)⁻¹ = x := mul_inv_eq_iff_eq_mul.mpr hx
  have hp := smallGroupElementProfile_conj (rep x) (conjugator x)
  rw [he] at hp
  exact hp.trans (c.computeProfile_eq h hsq hc ho squares hd involutions squareImage hi him (rep x)).symm

end Erdos1160.BinaryPermutationChart

/-- info: 'Erdos1160.BinaryPermutationChart.groupProfile_eq_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryPermutationChart.groupProfile_eq_computed
