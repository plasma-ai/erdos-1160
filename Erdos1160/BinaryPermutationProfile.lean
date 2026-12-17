module

public import Erdos1160.BinaryPermutationWitness
public import Erdos1160.SmallGroupProfile

/-!
# Checking profile features through triangular coordinates

Commutation with the generator tuple checks centrality. The square table
supplies the involutions for the remaining commuting count. A checked
conjugator can transfer the profile from a representative.
-/

@[expose] public section

open Finset Erdos1160.PrimePresentation

namespace Erdos1160

namespace BinaryPermutationChart

variable {n : ℕ}

/-- The point corresponding to a given generator. -/
def generatorPoint (c : BinaryPermutationChart n) (h : c.InversesChecked) (j : Fin n) : Point n :=
  (c.gen h j) (origin n)

/-- Commuting with the generator points is equivalent to centrality. -/
theorem central_iff_generator_commutes (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h) (x : Point n) :
    letI := c.group h hsq hc ho
    (∀ y : Point n, Commute x y) ↔ ∀ j : Fin n,
      c.mulPoint h x (c.generatorPoint h j) = c.mulPoint h (c.generatorPoint h j) x := by
  let _ := c.group h hsq hc ho
  constructor
  · intro hx j
    rw [← c.mul_eq_mulPoint h hsq hc ho, ← c.mul_eq_mulPoint h hsq hc ho]
    exact (hx (c.generatorPoint h j)).eq
  · intro hx y
    let e := (c.coordinateEquiv h hsq hc ho).mulEquiv
    have hrel (j : Fin n) : Commute (c.representative h x).val (c.gen h j) := by
      let p : c.generated h :=
        ⟨c.gen h j, mem_generatorPrefix (c.gen h) j j.isLt⟩
      have hp : e (c.generatorPoint h j) = p :=
        (c.coordinateEquiv h hsq hc ho).apply_symm_apply p
      have hcom : Commute x (c.generatorPoint h j) := by
        change x * c.generatorPoint h j = c.generatorPoint h j * x
        rw [c.mul_eq_mulPoint h hsq hc ho, c.mul_eq_mulPoint h hsq hc ho]
        exact hx j
      have ht := hcom.map e.toMonoidHom
      rw [show e.toMonoidHom (c.generatorPoint h j) = p from hp] at ht
      exact ht.map (c.generated h).subtype
    have hsub : c.generated h ≤ Subgroup.centralizer {(c.representative h x).val} := by
      change generatorPrefix (c.gen h) n ≤ _
      rw [generatorPrefix, Subgroup.closure_le]
      rintro _ ⟨j, _, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact (hrel j).eq
    apply Commute.of_map (f := e.toMonoidHom) e.injective
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp
      (hsub (c.representative h y).property) _ (Set.mem_singleton _)

/-- Count commuting involutions by filtering points with the checked square table. -/
theorem card_commuting_involutions_eq (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (squares : ℕ) (hs : ∀ x, entry n squares x = c.mulPoint h x x) (x : Point n) :
    letI := c.group h hsq hc ho
    Nat.card {y : Point n // y * y = 1 ∧ Commute x y} =
      ((univ : Finset (Point n)).filter fun y : Point n => entry n squares y = origin n ∧
        c.mulPoint h x y = c.mulPoint h y x).card := by
  let _ := c.group h hsq hc ho
  have hiff (y : Point n) : (y * y = 1 ∧ Commute x y) ↔
      (entry n squares y = origin n ∧ c.mulPoint h x y = c.mulPoint h y x) := by
    change (y * y = 1 ∧ x * y = y * x) ↔ _
    rw [hs y, ← c.one_eq_origin h hsq hc ho, ← c.mul_eq_mulPoint h hsq hc ho,
      ← c.mul_eq_mulPoint h hsq hc ho, ← c.mul_eq_mulPoint h hsq hc ho]
  have e : {y : Point n // y * y = 1 ∧ Commute x y} ≃
      {y : Point n // entry n squares y = origin n ∧
        c.mulPoint h x y = c.mulPoint h y x} :=
    (Equiv.refl (Point n)).subtypeEquiv hiff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

end BinaryPermutationChart

/-- Retain the commuting involution count only at noncentral square
involutions. The other features retain the full local information. -/
def SmallGroupElementProfile.reduced (p : SmallGroupElementProfile) : ℕ × ℕ × Bool × ℕ :=
  (p.order, p.squareRoots, p.central,
    if p.order = 2 ∧ p.central = false ∧ 0 < p.squareRoots then p.commutingInvolutions else 0)

/-- Inner conjugacy certificates allow the reduced profile to be computed
on one representative per fiber and then extended to all points. -/
theorem reduced_profile_of_conjugators {G : Type*} [Group G] [Fintype G]
    (rep conjugator : G → G) (hconj : ∀ x, conjugator x * rep x = x * conjugator x) :
    (smallGroupProfile G).map SmallGroupElementProfile.reduced =
      (Finset.univ : Finset G).val.map (fun x => (smallGroupElementProfile (rep x)).reduced) := by
  rw [smallGroupProfile, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  have he : conjugator x * rep x * (conjugator x)⁻¹ = x :=
    mul_inv_eq_iff_eq_mul.mpr (hconj x)
  have hp := smallGroupElementProfile_conj (rep x) (conjugator x)
  rw [he] at hp
  exact congrArg SmallGroupElementProfile.reduced hp

end Erdos1160

/-- info: 'Erdos1160.reduced_profile_of_conjugators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.reduced_profile_of_conjugators
