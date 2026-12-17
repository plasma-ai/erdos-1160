module

public import Erdos1160.OrderNineAlternatingAction
import Mathlib.Data.ZMod.Basic

/-!
# Alternating group actions on groups of order dividing nine

Adjoin a cyclic factor with trivial action to obtain a group of order nine.
The action on the original group is recovered by restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The Klein four subgroup acts trivially on any group of order dividing nine. -/
theorem kleinFour_le_ker_order_small_ternary_action {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N ∣ 9) (ρ : alternatingGroup (Fin 4) →* MulAut N) :
    alternatingGroup.kleinFour (Fin 4) ≤ ρ.ker := by
  let k := 9 / Nat.card N
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd (by decide) hN) Nat.card_pos
  let : NeZero k := ⟨hk.ne'⟩
  let C := Multiplicative (ZMod k)
  let : Finite C := inferInstanceAs (Finite (ZMod k))
  have hC : Nat.card C = k := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have hProd : Nat.card (N × C) = 9 := by
    rw [Nat.card_prod, hC, mul_comm]
    exact Nat.div_mul_cancel hN
  let pad : MulAut N →* MulAut (N × C) :=
    { toFun a := a.prodCongr (MulEquiv.refl C)
      map_one' := MulEquiv.ext fun _ => rfl
      map_mul' _ _ := MulEquiv.ext fun _ => rfl }
  have hInjective : Function.Injective pad := by
    intro a b hab
    exact MulEquiv.ext fun x => congrArg (fun e : MulAut (N × C) => (e (x, 1)).1) hab
  intro v hv
  have h := MonoidHom.mem_ker.mp (kleinFour_le_ker_order_nine_action hProd (pad.comp ρ) hv)
  exact MonoidHom.mem_ker.mpr (hInjective (h.trans pad.map_one.symm))

/-- info: 'Erdos1160.kleinFour_le_ker_order_small_ternary_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kleinFour_le_ker_order_small_ternary_action

end Erdos1160
