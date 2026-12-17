module

import all Erdos1160.OrderEightSemidihedralActions
import all Erdos1160.OrderEightSemidihedralActionValidation
import all Erdos1160.TernarySylowTwoOrderEightHoms
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoBlocks
import all Erdos1160.OrderEightActionCount
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases

/-!
# Semidihedral action representatives with a binary character
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) :=
  inferInstanceAs (DecidableEq (Fin 8))

private def characterCount : Fin 5 → ℕ := ![2, 4, 8, 4, 4]

private theorem card_ternary_unit_characters_le (i : Fin 5) :
    Nat.card (OrderEightParent i →* (ZMod 3)ˣ) ≤ characterCount i := by
  have hsq : Nat.card {u : (ZMod 3)ˣ // u ^ 2 = 1} ≤ 2 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq card_ternaryUnits
  fin_cases i
  · exact card_cyclic_model_homs_le.trans_eq card_ternaryUnits
  · exact (card_two_generator_model_invol_homs_le (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul card_ternaryUnits.le hsq)
  · exact card_elementary_model_homs_le.trans (Nat.pow_le_pow_left hsq 3)
  · exact (card_two_generator_model_invol_homs_le (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul card_ternaryUnits.le hsq)
  · exact (card_two_generator_model_homs_le (by decide +kernel)).trans
      (Nat.pow_le_pow_left card_ternaryUnits.le 2)

/-- The semidihedral coordinate and the binary character together need at
most 272 source-normalized action models. -/
private theorem exists_semidihedral_product_order_eight_action_models {P S : Type}
    [Group P] [Finite P] [Group S] [Finite S] (g : S →* MulAut P)
    (f : S →* ternaryTwoSubgroup × (ZMod 3)ˣ) (hf : Function.Injective f) :
    ∃ (I : Type) (_ : Finite I) (model : I → FiniteGrp.{0}), Nat.card I ≤ 272 ∧
      ∀ (i : Fin 5) (φ : OrderEightParent i →* S),
        ∃ j, Nonempty ((P ⋊[g.comp φ] OrderEightParent i) ≃* model j) := by
  classical
  let R (r : Fin 65) := orderEightSemidihedralActions r
  let J := Σ r : Fin 65, OrderEightParent (R r).1 →* (ZMod 3)ˣ
  let (r : Fin 65) : Finite (OrderEightParent (R r).1 →* (ZMod 3)ˣ) :=
    Finite.of_injective (fun u : OrderEightParent (R r).1 →* (ZMod 3)ˣ =>
      (u : OrderEightParent (R r).1 → (ZMod 3)ˣ)) DFunLike.coe_injective
  let realizes (j : J) (χ : OrderEightParent (R j.1).1 →* S) :=
    ∀ x, f (χ x) = (codeEquiv (decodeLabel ((R j.1).2 x)), j.2 x)
  let I := {j : J // ∃ χ, realizes j χ}
  let χ (r : I) := r.property.choose
  let (i : Fin 5) (ψ : OrderEightParent i →* S) : Finite (P ⋊[g.comp ψ] OrderEightParent i) :=
    Finite.of_equiv (P × OrderEightParent i) SemidirectProduct.equivProd.symm
  let model (r : I) := FiniteGrp.of (P ⋊[g.comp (χ r)] OrderEightParent (R r.val.1).1)
  have hJ : Nat.card J ≤ 272 := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ r : Fin 65, characterCount (R r).1 := Finset.sum_le_sum fun r _ =>
        card_ternary_unit_characters_le (R r).1
      _ = 272 := by decide +kernel
  refine ⟨I, inferInstance, model,
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hJ, ?_⟩
  intro i φ
  let f₁ := (MonoidHom.fst _ _).comp f
  obtain ⟨r, hi, u, hu⟩ := normalize_semidihedral_action i (f₁.comp φ)
  change (R r).1 = i at hi
  subst i
  let ψ := φ.comp u.toMonoidHom
  let v : OrderEightParent (R r).1 →* (ZMod 3)ˣ := (MonoidHom.snd _ _).comp (f.comp ψ)
  let d : J := ⟨r, v⟩
  have hψ : realizes d ψ := fun x => Prod.ext (hu x) rfl
  let j : I := ⟨d, ψ, hψ⟩
  have hχ : ∀ x : OrderEightParent (R r).1, χ j x = ψ x :=
    fun x => hf ((j.property.choose_spec x).trans (hψ x).symm)
  refine ⟨j, ⟨SemidirectProduct.congr (MulEquiv.refl P) u.symm ?_⟩⟩
  intro x
  have he : χ j (u.symm x) = φ x := by rw [hχ]; exact congrArg φ (u.apply_symm_apply x)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he]
  rfl

end Erdos1160
