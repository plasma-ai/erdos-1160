module

public import Erdos1160.OrderTwoHundredSixteenKlein
import Erdos1160.KleinOddActionBound
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderTwoActions
import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Normalized involutions in the Klein four branch at order 216
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Two := Multiplicative (ZMod 2)

private def swapKlein : MulAut Klein where
  toFun x := Multiplicative.ofAdd x.toAdd.swap
  invFun x := Multiplicative.ofAdd x.toAdd.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def Normalizable (a : MulAut Klein) : Prop :=
  a ^ 2 = 1 → ∃ u : MulAut Klein, u * a * u⁻¹ = 1 ∨ u * a * u⁻¹ = swapKlein

private instance (a : MulAut Klein) : Decidable (Normalizable a) := by
  unfold Normalizable
  infer_instance

private theorem involution_normalize : ∀ a : MulAut Klein, Normalizable a := by
  decide +kernel

private theorem card_normalized_involutions_le :
    Nat.card {a : MulAut Klein // a = 1 ∨ a = swapKlein} ≤ 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem exists_klein_action_models_of_order_fifty_four (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 54) :
    ∃ (I : Type) (_ : Finite I) (model : I → FiniteGrp.{0}), Nat.card I ≤ 54 ∧
      ∀ φ : H →* MulAut Klein, ∃ j, Nonempty (Klein ⋊[φ] H ≃* model j) := by
  obtain ⟨A, hA, φ, ⟨e⟩⟩ := order_fifty_four_split H hH
  let H' := A ⋊[φ] Two
  let : Finite H' := Finite.of_equiv (A × Two) SemidirectProduct.equivProd.symm
  let : Finite (MulAut Klein) :=
    Finite.of_injective (fun f : MulAut Klein => (f : Klein → Klein)) DFunLike.coe_injective
  let (P : Type) [Group P] [Finite P] : Finite (P →* MulAut Klein) :=
    Finite.of_injective (fun u : P →* MulAut Klein => (u : P → MulAut Klein)) DFunLike.coe_injective
  let (ψ : H' →* MulAut Klein) : Finite (Klein ⋊[ψ] H') :=
    Finite.of_equiv (Klein × H') SemidirectProduct.equivProd.symm
  let I := {ψ : H' →* MulAut Klein //
    ψ (SemidirectProduct.inr orderTwoGenerator) = 1 ∨
      ψ (SemidirectProduct.inr orderTwoGenerator) = swapKlein}
  let model (j : I) := FiniteGrp.of (Klein ⋊[j.val] H')
  refine ⟨I, inferInstance, model, ?_, ?_⟩
  · let f (j : I) : (A →* MulAut Klein) × {a : MulAut Klein // a = 1 ∨ a = swapKlein} :=
      (j.val.comp SemidirectProduct.inl, ⟨j.val (SemidirectProduct.inr orderTwoGenerator), j.property⟩)
    have hf : Function.Injective f := by
      intro j k h
      apply Subtype.ext
      apply SemidirectProduct.hom_ext (congrArg Prod.fst h)
      apply MonoidHom.ext
      intro z
      rcases eq_one_or_orderTwoGenerator z with rfl | rfl
      · simp
      · exact congrArg (fun p => p.2.val) h
    calc
      _ ≤ Nat.card ((A →* MulAut Klein) × {a : MulAut Klein // a = 1 ∨ a = swapKlein}) :=
        Nat.card_le_card_of_injective f hf
      _ ≤ 54 := by
        rw [Nat.card_prod]
        exact Nat.mul_le_mul (card_klein_four_actions_of_order_twenty_seven_le hA)
          card_normalized_involutions_le
  · intro ψ
    let χ := ψ.comp e.symm.toMonoidHom
    let t : H' := SemidirectProduct.inr orderTwoGenerator
    have ht : t ^ 2 = 1 := by
      change SemidirectProduct.inr orderTwoGenerator ^ 2 = 1
      rw [pow_two, ← map_mul, orderTwoGenerator_mul_self, map_one]
    obtain ⟨u, hu⟩ := involution_normalize (χ t) (by rw [← map_pow, ht, map_one])
    let χ' := (MulAut.congr u).toMonoidHom.comp χ
    have hn : χ' t = 1 ∨ χ' t = swapKlein := hu
    exact ⟨⟨χ', hn⟩, ⟨SemidirectProduct.congr' u e⟩⟩

/-- The fixed representative for the nontrivial involution reduces the number
of groups in the Klein four split family to at most 1,620. -/
theorem g_two_hundred_sixteen_klein_semidirect_le_1620 :
    gWith HasKleinFourSemidirectFiftyFour 216 ≤ 1620 := by
  classical
  let X := cls '' {H : FiniteGrp.{0} | Nat.card H = 54}
  let : Fintype X := (classes_finite 54).fintype
  let H (x : X) : FiniteGrp.{0} := x.property.choose
  have hH (x : X) : Nat.card (H x) = 54 := x.property.choose_spec.1
  have hCls (x : X) : cls (H x) = x.val := x.property.choose_spec.2
  choose I hI model hcard hmodel using fun x : X =>
    exists_klein_action_models_of_order_fifty_four (H x) (hH x)
  let (x : X) : Finite (I x) := hI x
  let F (s : Sigma I) := cls (model s.1 s.2)
  have hcover : classesWith HasKleinFourSemidirectFiftyFour 216 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨_, H', hH', φ, ⟨e⟩⟩, rfl⟩
    let x : X := ⟨cls H', H', hH', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff H' (H x)).mp (hCls x).symm
    let ψ := (MulAut.congr (MulEquiv.refl Klein)).toMonoidHom.comp (φ.comp u.symm.toMonoidHom)
    let v : (Klein ⋊[φ] H') ≃* (Klein ⋊[ψ] H x) :=
      SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl Klein) u
    obtain ⟨j, ⟨w⟩⟩ := hmodel x ψ
    exact ⟨⟨x, j⟩, (cls_eq_iff _ _).mpr ⟨((e.trans v).trans w).symm⟩⟩
  have hcount : Fintype.card X ≤ 30 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_fifty_four_le_thirty
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Sigma I) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (I x) := Nat.card_sigma
    _ ≤ ∑ _x : X, 54 := Finset.sum_le_sum fun x _ => hcard x
    _ = Fintype.card X * 54 := by simp
    _ ≤ 1620 := Nat.mul_le_mul_right 54 hcount

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_klein_semidirect_le_1620' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_klein_semidirect_le_1620
