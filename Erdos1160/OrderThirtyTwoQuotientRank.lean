module

public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.RankTwoGroup

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generator and character checks on the order-thirty-two quotients

Words in a generating tuple reduce multiplication checks to its generator
columns. Characters dual to such a tuple certify its generator rank.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The order-thirty-two table index places the quotient coordinate in the
low four bits and the central coordinate in the fifth bit. -/
def orderThirtyTwoTableEquiv (i : Fin 14) (k : ℕ) : OrderThirtyTwoModel i k ≃ Fin 32 :=
  (Equiv.prodComm (Fin 16) (Fin 2)).trans finProdFinEquiv

/-- The quotient table, using the certified order-sixteen multiplication
and the cocycle of the order-thirty-two model. -/
def orderThirtyTwoTableMul (i : Fin 14) (k : ℕ) (a b : Fin 32) : Fin 32 :=
  let e := orderThirtyTwoTableEquiv i k
  e (e.symm a * e.symm b)

@[simp] theorem orderThirtyTwoTableEquiv_one (i : Fin 14) (k : ℕ) :
    orderThirtyTwoTableEquiv i k 1 = 0 := rfl

/-- A map defined on a group respects multiplication once it respects right
multiplication by a generating tuple with explicit words. -/
theorem map_mul_of_generator_words {Q R I : Type*} [Group Q] [Monoid R]
    (g : I → Q) (word : Q → List I) (hw : ∀ a, ((word a).map g).prod = a)
    (f : Q → R) (h₁ : f 1 = 1) (hm : ∀ a j, f (a * g j) = f a * f (g j)) :
    ∀ a b, f (a * b) = f a * f b := by
  have h (w : List I) (x : Q) : f (x * (w.map g).prod) = f x * f ((w.map g).prod) := by
    induction w generalizing x with
    | nil => simp [h₁]
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, ih, hm, mul_assoc, ih (g j)]
  intro a b
  exact hw b ▸ h (word b) a

/-- A word chart on `d` generators gives a generator rank upper bound. -/
theorem group_rank_le_of_generator_words {Q : Type*} [Group Q] [Finite Q] (d : ℕ)
    (g : Fin d → Q) (word : Q → List (Fin d)) (hw : ∀ a, ((word a).map g).prod = a) :
    Group.rank Q ≤ d := by
  classical
  let S := Finset.univ.image g
  have he : (↑S : Set Q) = Set.range g := by simp [S]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    apply top_unique
    intro a _
    rw [← hw a]
    apply Subgroup.list_prod_mem
    simp only [List.mem_map]
    rintro _ ⟨j, _, rfl⟩
    exact Subgroup.subset_closure (Set.mem_range_self j)
  exact (Group.rank_le (he.symm ▸ hg)).trans (Finset.card_image_le.trans_eq (by simp))

/-- A binary coordinate projection is surjective if all standard basis vectors
occur as images. This certifies a lower bound on the generator rank. -/
theorem group_rank_ge_of_binary_images {Q : Type*} [Group Q] [Finite Q] (d : ℕ)
    (f : Q →* Multiplicative (Fin d → ZMod 2)) (g : Fin d → Q)
    (hf : ∀ j, f (g j) = Multiplicative.ofAdd (Pi.single j 1)) : d ≤ Group.rank Q := by
  classical
  have hsurj : Function.Surjective f := by
    intro x
    suffices h : x ∈ f.range from h
    have hx : x = ∏ j : Fin d, Multiplicative.ofAdd (Pi.single j (x.toAdd j)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      ext i
      simp [sum_apply, Pi.single_apply]
    rw [hx]
    apply f.range.prod_mem
    intro j _
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (x.toAdd j) with h | h
    · simp [h, Pi.single_zero]
    · exact ⟨g j, by rw [h, hf]⟩
  rw [← rank_binary_coordinates d]
  exact Group.rank_le_of_surjective f hsurj

end Erdos1160
