module

public import Mathlib.GroupTheory.PGroup

/-!
# Fixed points for a map commuting with a prime-order action
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- If a finite prime-order action has one fixed point, a commuting map has
one fixed point modulo the order of the acting group. -/
theorem card_fixedPoints_modEq_one_of_commutes {P X : Type*} [Group P] [Finite P]
    [Finite X] [MulAction P X] {p : ℕ} [Fact p.Prime] (hP : Nat.card P = p)
    (hfix : Nat.card (fixedPoints P X) = 1) (f : X → X)
    (hcomm : ∀ (g : P) (x : X), f (g • x) = g • f x) :
    Nat.card (Function.fixedPoints f) ≡ 1 [MOD p] := by
  let T := Function.fixedPoints f
  let : MulAction P T :=
    { smul := fun g x => ⟨g • (x : X), by
        have hx : f (x : X) = x := x.property
        change f (g • (x : X)) = g • (x : X)
        rw [hcomm, hx]⟩
      one_smul := fun x => Subtype.ext (one_smul P (x : X))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : X)) }
  obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hfix
  have hffix (x : fixedPoints P X) : f (x : X) = x := by
    have hfx : f (x : X) ∈ fixedPoints P X := mem_fixedPoints.mpr (fun g => by
      rw [← hcomm, (mem_fixedPoints.mp x.property) g])
    exact congrArg Subtype.val ((hx₀ ⟨f (x : X), hfx⟩).trans (hx₀ x).symm)
  let e : fixedPoints P T ≃ fixedPoints P X :=
    { toFun := fun x => ⟨x.val.val, mem_fixedPoints.mpr (fun g =>
        congrArg Subtype.val ((mem_fixedPoints.mp x.property) g))⟩
      invFun := fun x => ⟨⟨(x : X), hffix x⟩, mem_fixedPoints.mpr (fun g =>
        Subtype.ext ((mem_fixedPoints.mp x.property) g))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPG : IsPGroup p P := IsPGroup.of_card (hP.trans (pow_one p).symm)
  have hm := hPG.card_modEq_card_fixedPoints T
  rw [Nat.card_congr e, hfix] at hm
  exact hm

end Erdos1160

/-- info: 'Erdos1160.card_fixedPoints_modEq_one_of_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixedPoints_modEq_one_of_commutes
