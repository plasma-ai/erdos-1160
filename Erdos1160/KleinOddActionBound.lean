module

public import Erdos1160.KleinOddActions
import all Erdos1160.KleinOddActions
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private def ternaryCharacter : Multiplicative (ZMod 3) →* ZMod 7 where
  toFun x := 2 ^ x.toAdd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem ternaryCharacter_injective : Function.Injective ternaryCharacter := by
  decide +kernel

private def toEvenPermutations {H : Type*} [Group H] [Finite H] (hH : Odd (Nat.card H))
    (φ : H →* MulAut Klein) : H →* alternatingGroup Nonidentity :=
  (kleinPerm.comp φ).codRestrict _ fun x => Equiv.Perm.mem_alternatingGroup.mpr (by
    let f := Equiv.Perm.sign.comp (kleinPerm.comp φ)
    change f x = 1
    have hH' : orderOf (f x) ∣ Nat.card H :=
      (orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)
    have h2 : orderOf (f x) ∣ 2 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_units_int] using orderOf_dvd_natCard (f x)
    have h := Nat.dvd_gcd hH' h2
    rw [hH.coprime_two_right.gcd_eq_one] at h
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))

/-- The number of actions of a finite odd-order group on the Klein four group is
at most the order of the acting group. -/
theorem card_klein_four_actions_of_odd_card_le {H : Type*} [Group H] [Finite H]
    (hH : Odd (Nat.card H)) :
    Nat.card (H →* MulAut (Multiplicative (ZMod 2 × ZMod 2))) ≤ Nat.card H := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e := mulEquivOfPrimeCardEq card_alternating_nonidentity h3
  let encode (φ : H →* MulAut Klein) : H →* ZMod 7 :=
    ternaryCharacter.comp (e.toMonoidHom.comp (toEvenPermutations hH φ))
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply MonoidHom.ext
    intro x
    apply kleinPerm_injective
    exact congrArg Subtype.val (e.injective (ternaryCharacter_injective (DFunLike.congr_fun h x)))
  let : Fintype H := Fintype.ofFinite H
  let : Finite (H →* MulAut Klein) := Finite.of_injective
    (fun φ : H →* MulAut Klein => (encode φ : H → ZMod 7)) (DFunLike.coe_injective.comp hi)
  let : Fintype (H →* MulAut Klein) := Fintype.ofFinite _
  have hli := (linearIndependent_monoidHom H (ZMod 7)).comp encode hi
  simpa only [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using
    LinearIndependent.fintype_card_le_finrank hli

/-- A group of order twenty-seven has at most twenty-seven Klein four actions. -/
theorem card_klein_four_actions_of_order_twenty_seven_le {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 27) :
    Nat.card (H →* MulAut (Multiplicative (ZMod 2 × ZMod 2))) ≤ 27 := by
  have hOdd : Odd (Nat.card H) := by rw [hH]; decide
  exact (card_klein_four_actions_of_odd_card_le hOdd).trans_eq hH

/-- info: 'Erdos1160.card_klein_four_actions_of_order_twenty_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_klein_four_actions_of_order_twenty_seven_le

end Erdos1160
