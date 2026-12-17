module

public import Erdos1160.OrderFourHundredThirtyTwoInvariantThree
public import Mathlib.LinearAlgebra.Dual.Lemmas
import all Erdos1160.OrderFourHundredThirtyTwoInvariantThree

/-! # Small subgroups of the elementary kernel of order 27 -/

@[expose] public section

namespace Erdos1160.Order12960

theorem card_lines_and_planes {A : Type*} [CommGroup A] [Finite A] (ha : Nat.card A = 27)
    (hcube : ∀ x : A, x ^ 3 = 1) :
    Nat.card {W : Subgroup A // Nat.card W = 3} = 13 ∧
      Nat.card {W : Subgroup A // Nat.card W = 9} ≤ 13 := by
  classical
  refine ⟨card_order_three_subgroups_of_elementary_twenty_seven ha hcube, ?_⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let V := Additive A
  let : Module (ZMod 3) V := AddCommGroup.zmodModule fun x => Additive.toMul.injective (hcube x.toMul)
  let : Module.Finite (ZMod 3) V := Module.Finite.of_finite
  let e : Subgroup A ≃o Submodule (ZMod 3) V :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule 3)
  have hv : Module.finrank (ZMod 3) V = 3 := by
    apply Nat.pow_right_injective Nat.prime_three.one_lt
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := V)
    rw [Nat.card_zmod, show Nat.card V = 27 from ha] at h
    exact h.symm
  let D := Module.Dual (ZMod 3) V
  let : Finite D := Finite.of_injective (fun l : D => (l : V → ZMod 3)) DFunLike.coe_injective
  let : Finite (Submodule (ZMod 3) D) := Finite.of_injective (fun W : Submodule (ZMod 3) D => (W : Set D)) SetLike.coe_injective
  have hd : Nat.card D = 27 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod, Subspace.dual_finrank_eq, hv]
    decide
  let f (W : {W : Subgroup A // Nat.card W = 9}) :
      {L : Submodule (ZMod 3) D // Module.finrank (ZMod 3) L = 1} := by
    have hW : Nat.card (e W.val) = 3 ^ Module.finrank (ZMod 3) (e W.val) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
    change Nat.card W.val = _ at hW
    rw [W.property] at hW
    have hr : Module.finrank (ZMod 3) (e W.val) = 2 := Nat.pow_right_injective Nat.prime_three.one_lt hW.symm
    have hs : Module.finrank (ZMod 3) (e W.val) + Module.finrank (ZMod 3) (e W.val).dualAnnihilator =
        Module.finrank (ZMod 3) V := Subspace.finrank_add_finrank_dualAnnihilator_eq (e W.val)
    rw [hr, hv] at hs
    exact ⟨(e W.val).dualAnnihilator, by
      change Module.finrank (ZMod 3) (e W.val).dualAnnihilator = 1
      omega⟩
  have hi : Function.Injective f := fun x y eq => Subtype.ext
    (e.injective (Subspace.dualAnnihilator_inj.mp (congrArg Subtype.val eq)))
  exact (Nat.card_le_card_of_injective f hi).trans_eq (by
    rw [← Nat.card_congr (Projectivization.equivSubmodule (ZMod 3) D), Projectivization.card'',
      Nat.card_zmod, hd])

end Erdos1160.Order12960
