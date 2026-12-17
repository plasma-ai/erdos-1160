module

public import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Automorphisms of groups of order four

An automorphism fixes the identity and acts faithfully on the other three elements.
-/

@[expose] public section

namespace Erdos1160

private theorem exists_order_four_mulAut_perm {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 4) :
    ∃ f : MulAut N →* Equiv.Perm (Fin 3), Function.Injective f := by
  classical
  let X := {x : N // x ≠ 1}
  have hX : Nat.card X + 1 = 4 := by
    rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe (1 : N)), hN]
  let : Fintype X := Fintype.ofFinite X
  let e : X ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    omega)
  let restrict : MulAut N →* Equiv.Perm X :=
    { toFun := fun α => α.toEquiv.subtypeEquiv (fun _ => α.map_eq_one_iff.not.symm)
      map_one' := by ext x; rfl
      map_mul' := fun α β => by ext x; rfl }
  have hinj : Function.Injective restrict := by
    intro α β h
    apply MulEquiv.ext
    intro x
    by_cases hx : x = 1
    · simp [hx]
    · exact congrArg (fun σ : Equiv.Perm X => (σ ⟨x, hx⟩).val) h
  exact ⟨e.permCongrHom.toMonoidHom.comp restrict, e.permCongrHom.injective.comp hinj⟩

/-- The automorphism group of a group of order four has order dividing six. -/
theorem card_mulAut_order_four_dvd_six {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 4) : Nat.card (MulAut N) ∣ 6 := by
  obtain ⟨f, hf⟩ := exists_order_four_mulAut_perm hN
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 by decide] at hd
  exact hd

/-- A group of order four admits at most three nonidentity involutions as automorphisms. -/
theorem card_nonidentity_involutive_mulAut_order_four_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 4) : Nat.card {α : MulAut N // α ^ 2 = 1 ∧ α ≠ 1} ≤ 3 := by
  obtain ⟨f, hf⟩ := exists_order_four_mulAut_perm hN
  let encode (α : {α : MulAut N // α ^ 2 = 1 ∧ α ≠ 1}) :
      {σ : Equiv.Perm (Fin 3) // σ ^ 2 = 1 ∧ σ ≠ 1} :=
    ⟨f α.val, (map_pow f _ _).symm.trans
      ((congrArg f α.property.1).trans f.map_one), fun h => α.property.2 (hf (h.trans f.map_one.symm))⟩
  have hinj : Function.Injective encode :=
    fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hcard : Nat.card {σ : Equiv.Perm (Fin 3) // σ ^ 2 = 1 ∧ σ ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  exact (Nat.card_le_card_of_injective encode hinj).trans_eq hcard

end Erdos1160

/-- info: 'Erdos1160.card_mulAut_order_four_dvd_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_order_four_dvd_six

/-- info: 'Erdos1160.card_nonidentity_involutive_mulAut_order_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_nonidentity_involutive_mulAut_order_four_le
