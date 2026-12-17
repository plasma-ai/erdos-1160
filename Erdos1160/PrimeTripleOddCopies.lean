module

public import Erdos1160.PrimeTripleEvenImage
public import Erdos1160.PrimeTripleOrbitCopies

/-! # A faithful even action cannot consist of three copies of the degree-37 action -/

@[expose] public section

open MulAction Equiv

namespace Erdos1160

theorem false_of_order148_three_orbits {H B : Type*} [Group H] [Finite H] [Fintype B]
    [DecidableEq B] [MulAction H B] (hH : Nat.card H = 148) (hB : Nat.card B = 111)
    (hsub : ∀ u : B, Nat.card (orbit H u) = 37)
    (hf : Function.Injective (toPermHom H B)) (hsign : ∀ g : H, Perm.sign (toPermHom H B g) = 1) :
    False := by
  classical
  obtain ⟨D, hY, e, he⟩ := order148_orbit_copies hH hB hsub
  let Y := H ⧸ D
  let : Fintype Y := Fintype.ofFinite _
  let f := toPermHom H Y
  have hfy : Function.Injective f := by
    intro g h hh
    apply hf
    ext1 b
    obtain ⟨⟨i,y⟩, rfl⟩ := e.surjective b
    change g • e (i,y) = h • e (i,y)
    rw [← he, ← he]
    exact congrArg (fun a : Perm Y => e (i,a y)) hh
  apply false_of_order148_even_image hH (Nat.card_eq_fintype_card.symm.trans hY) f hfy
  intro g
  have hs := Perm.sign_eq_sign_of_equiv (Equiv.prodCongrRight (fun _ : Fin 3 => f g))
    (toPermHom H B g) e (fun ⟨i,y⟩ => he g i y)
  rw [Perm.sign_prodCongrRight, hsign] at hs
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hs
  rcases Int.units_eq_one_or (Perm.sign (f g)) with h | h
  · exact h
  · rw [h] at hs
    exact (by decide : ¬ (-1 : ℤˣ) ^ 3 = 1) hs |>.elim

end Erdos1160
