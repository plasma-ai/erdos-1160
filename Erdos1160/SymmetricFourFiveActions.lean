module

public import Erdos1160.NormalPrime
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.SymmetricFourCentralExtension

/-!
# Actions of the symmetric group on four letters on the cyclic group of order five

The three-cycle must map to the identity. The image of the transposition
therefore determines the action, and it can take at most two values.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- When the target has no nontrivial cube root of one, a homomorphism
from the symmetric group on four letters is determined by the image of
the transposition in its generating pair. -/
theorem card_hom_symmetric_four_le_square_roots {A : Type*} [Group A] [Finite A]
    (hcube : ∀ a : A, a ^ 3 = 1 → a = 1) :
    Nat.card ((Equiv.Perm (Fin 4)) →* A) ≤ Nat.card {a : A // a ^ 2 = 1} := by
  let encode (f : Equiv.Perm (Fin 4) →* A) : {a : A // a ^ 2 = 1} :=
    ⟨f twoPermutation, by rw [← map_pow, twoPermutation_sq, map_one]⟩
  refine Nat.card_le_card_of_injective encode ?_
  intro f g h
  have hthree (φ : Equiv.Perm (Fin 4) →* A) : φ threePermutation = 1 :=
    hcube _ (by rw [← map_pow, threePermutation_cube, map_one])
  apply MonoidHom.eq_of_eqOn_dense symmetric_four_two_three_generates
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact congrArg Subtype.val h
  · exact (hthree f).trans (hthree g).symm

/-- At most two actions of a symmetric complement of order twenty-four
on the cyclic group of order five exist. -/
theorem card_symmetric_four_actions_on_cyclic_five_le_two :
    Nat.card ((Equiv.Perm (Fin 4)) →* MulAut (CyclicPrime 5)) ≤ 2 := by
  have hcard : Nat.card (CyclicPrime 5) = 5 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : MulAut (CyclicPrime 5) ≃* (ZMod 5)ˣ :=
    cast (congrArg (fun n => MulAut (CyclicPrime 5) ≃* (ZMod n)ˣ) hcard)
      (IsCyclic.mulAutMulEquiv (CyclicPrime 5))
  let : Finite (MulAut (CyclicPrime 5)) := Finite.of_equiv (ZMod 5)ˣ e.symm.toEquiv
  have hcube : ∀ u : (ZMod 5)ˣ, u ^ 3 = 1 → u = 1 := by decide +kernel
  have hAut (a : MulAut (CyclicPrime 5)) (ha : a ^ 3 = 1) : a = 1 :=
    e.injective ((hcube _ (by rw [← map_pow, ha, map_one])).trans (map_one e).symm)
  have hsquare (a : MulAut (CyclicPrime 5)) : a ^ 2 = 1 ↔ e a ^ 2 = 1 := by
    rw [← map_pow, ← map_one e, e.injective.eq_iff]
  refine (card_hom_symmetric_four_le_square_roots hAut).trans ?_
  let roots : {a : MulAut (CyclicPrime 5) // a ^ 2 = 1} ≃ {u : (ZMod 5)ˣ // u ^ 2 = 1} :=
    e.toEquiv.subtypeEquiv hsquare
  rw [Nat.card_congr roots, Nat.card_eq_fintype_card]
  decide +kernel

/--
info: 'Erdos1160.card_symmetric_four_actions_on_cyclic_five_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_symmetric_four_actions_on_cyclic_five_le_two

end Erdos1160
