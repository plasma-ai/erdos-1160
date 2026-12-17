module

public import Erdos1160.OrderTwoHundredSixteenKleinSharp
import all Erdos1160.OrderTwoHundredSixteenKleinSharp
import all Erdos1160.CentralPresentationInversionCount
import all Erdos1160.KleinOddActionBound
import all Erdos1160.KleinOddActions
import all Erdos1160.OrderTwoHundredSixteenNormalTwo
import Erdos1160.OrderTwoActions
import Erdos1160.NormalThreeRankCount
import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Inverting the odd character in the Klein four extension
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Three := Multiplicative (ZMod 3)

private def conjugation_inverts_order_three (a : MulAut Klein) : Prop :=
  a ^ 3 = 1 → swapKlein * a * swapKlein⁻¹ = a⁻¹

private instance (a : MulAut Klein) : Decidable (conjugation_inverts_order_three a) := by
  unfold conjugation_inverts_order_three
  infer_instance

private theorem conjugation_inverts_order_three_all :
    ∀ a : MulAut Klein, conjugation_inverts_order_three a := by decide +kernel

private theorem three_fixed_of_eq_inv : ∀ a : Three, a = a⁻¹ → a = 1 := by
  change ∀ a : ZMod 3, a = -a → a = 0
  decide +kernel

private theorem exists_klein_action_models_with_odd_sign {A : Type} [Group A] [Finite A]
    (hA : Nat.card A = 27) (δ : Two →* MulAut A) :
    ∃ (I : Type 1) (_ : Finite I) (model : I → FiniteGrp.{0}), Nat.card I ≤ 28 ∧
      ∀ φ : A ⋊[δ] Two →* MulAut Klein, ∃ j, Nonempty (Klein ⋊[φ] (A ⋊[δ] Two) ≃* model j) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let H := A ⋊[δ] Two
  let : Finite H := Finite.of_equiv (A × Two) SemidirectProduct.equivProd.symm
  let : Finite (MulAut Klein) :=
    Finite.of_injective (fun f : MulAut Klein => (f : Klein → Klein)) DFunLike.coe_injective
  let : Finite (H →* MulAut Klein) :=
    Finite.of_injective (fun f : H →* MulAut Klein => (f : H → MulAut Klein)) DFunLike.coe_injective
  let : Finite (A →* Three) :=
    Finite.of_injective (fun f : A →* Three => (f : A → Three)) DFunLike.coe_injective
  let (φ : H →* MulAut Klein) : Finite (Klein ⋊[φ] H) :=
    Finite.of_equiv (Klein × H) SemidirectProduct.equivProd.symm
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hOdd : Odd (Nat.card A) := by rw [hA]; decide
  let t : H := SemidirectProduct.inr orderTwoGenerator
  let bmark (b : Bool) : MulAut Klein := if b then swapKlein else 1
  let R (b : Bool) := {φ : H →* MulAut Klein // φ t = bmark b}
  let code {b : Bool} (φ : R b) := cls (FiniteGrp.of (Klein ⋊[φ.val] H))
  let X (b : Bool) := Set.range (code (b := b))
  let (b : Bool) : Finite (X b) := (Set.finite_range _).to_subtype
  let φ {b : Bool} (x : X b) := x.property.choose
  have hcls {b : Bool} (x : X b) : code (φ x) = x.val := x.property.choose_spec
  let e : alternatingGroup Nonidentity ≃* Three := mulEquivOfPrimeCardEq card_alternating_nonidentity hThree
  let atOdd (u : H →* MulAut Klein) := toEvenPermutations hOdd (u.comp SemidirectProduct.inl)
  let mark {b : Bool} (x : X b) : A →* Three := e.toMonoidHom.comp (atOdd (φ x).val)
  have hkey {b : Bool} (x y : X b) (a : A) (h : mark x a = mark y a) :
      (φ x).val (SemidirectProduct.inl a) = (φ y).val (SemidirectProduct.inl a) :=
    kleinPerm_injective (congrArg Subtype.val (e.injective h))
  have hkey_inv {b : Bool} (x y : X b) (a : A) (h : mark x a = (mark y a)⁻¹) :
      (φ x).val (SemidirectProduct.inl a) = ((φ y).val (SemidirectProduct.inl a))⁻¹ := by
    apply kleinPerm_injective
    rw [map_inv]
    exact congrArg Subtype.val (e.injective (h.trans (map_inv e _).symm))
  have hmark_inj (b : Bool) : Function.Injective (mark (b := b)) := by
    intro x y he
    have heq : (φ x).val = (φ y).val := by
      apply SemidirectProduct.hom_ext
      · exact MonoidHom.ext fun a => hkey x y a (DFunLike.congr_fun he a)
      · apply MonoidHom.ext
        intro z
        rcases eq_one_or_orderTwoGenerator z with rfl | rfl
        · simp
        · exact (φ x).property.trans (φ y).property.symm
    exact Subtype.ext ((hcls x).symm.trans ((congrArg (fun r : R b => code r)
      (Subtype.ext heq : φ x = φ y)).trans (hcls y)))
  have hmark_inv (b : Bool) (x y : X b) (he : mark x = (mark y)⁻¹) : x = y := by
    let χ := (MulAut.congr swapKlein).toMonoidHom.comp (φ y).val
    have hcubed (a : A) : ((φ y).val (SemidirectProduct.inl a)) ^ 3 = 1 := by
      apply kleinPerm_injective
      rw [map_pow, map_one]
      have h := pow_card_eq_one' (x := atOdd (φ y).val a)
      rw [card_alternating_nonidentity] at h
      exact congrArg Subtype.val h
    have heq : χ = (φ x).val := by
      apply SemidirectProduct.hom_ext
      · apply MonoidHom.ext
        intro a
        change swapKlein * (φ y).val (SemidirectProduct.inl a) * swapKlein⁻¹ = _
        rw [conjugation_inverts_order_three_all _ (hcubed a)]
        exact (hkey_inv x y a (DFunLike.congr_fun he a)).symm
      · apply MonoidHom.ext
        intro z
        rcases eq_one_or_orderTwoGenerator z with rfl | rfl
        · simp
        · change swapKlein * (φ y).val (SemidirectProduct.inr orderTwoGenerator) * swapKlein⁻¹ =
            (φ x).val (SemidirectProduct.inr orderTwoGenerator)
          change swapKlein * (φ y).val t * swapKlein⁻¹ = (φ x).val t
          rw [(φ y).property, (φ x).property]
          cases b <;> simp [bmark, mul_assoc]
    have hw : Nonempty (Klein ⋊[(φ y).val] H ≃* Klein ⋊[(φ x).val] H) := by
      rw [← heq]
      exact ⟨SemidirectProduct.congr' swapKlein (MulEquiv.refl H)⟩
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).2
      (hw.map MulEquiv.symm)).trans (hcls y)))
  have hbound (b : Bool) : Nat.card (X b) ≤ 14 := by
    have hfix (u : A →* Three) (hu : u = u⁻¹) : u = 1 :=
      MonoidHom.ext fun x => three_fixed_of_eq_inv (u x) (DFunLike.congr_fun hu x)
    have hcode := twice_card_le_of_inversion (mark (b := b)) (hmark_inj b) (hmark_inv b) hfix
    have hrank := rank_order_twenty_seven_le_three hA
    have hcount : Nat.card (A →* Three) ≤ 27 := by
      have h := Erdos1160.card_monoidHom_le_card_pow_rank A Three
      rw [hThree] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) hrank)
    omega
  let I := Σ b : Bool, X b
  let model (j : I) := FiniteGrp.of (Klein ⋊[(φ j.2).val] H)
  refine ⟨I, inferInstance, model, ?_, ?_⟩
  · let : Fintype Bool := inferInstance
    rw [Nat.card_sigma]
    exact (Finset.sum_le_sum fun b _ => hbound b).trans_eq (by decide)
  · intro u
    have ht : t ^ 2 = 1 := by
      change SemidirectProduct.inr orderTwoGenerator ^ 2 = 1
      rw [pow_two, ← map_mul, orderTwoGenerator_mul_self, map_one]
    obtain ⟨v, hv₀ | hv₁⟩ := involution_normalize (u t) (by rw [← map_pow, ht, map_one])
    · let z : R false := ⟨(MulAut.congr v).toMonoidHom.comp u, hv₀⟩
      let x : X false := ⟨code z, z, rfl⟩
      have he : Nonempty (Klein ⋊[z.val] H ≃* model ⟨false, x⟩) :=
        (cls_eq_iff _ _).1 (hcls x).symm
      exact ⟨⟨false, x⟩, he.map fun w => (SemidirectProduct.congr' v (MulEquiv.refl H)).trans w⟩
    · let z : R true := ⟨(MulAut.congr v).toMonoidHom.comp u, hv₁⟩
      let x : X true := ⟨code z, z, rfl⟩
      have he : Nonempty (Klein ⋊[z.val] H ≃* model ⟨true, x⟩) :=
        (cls_eq_iff _ _).1 (hcls x).symm
      exact ⟨⟨true, x⟩, he.map fun w => (SemidirectProduct.congr' v (MulEquiv.refl H)).trans w⟩

private theorem exists_klein_action_models_of_order_fifty_four_with_sign {H : Type} [Group H] [Finite H]
    (hH : Nat.card H = 54) :
    ∃ (I : Type 1) (_ : Finite I) (model : I → FiniteGrp.{0}), Nat.card I ≤ 28 ∧
      ∀ φ : H →* MulAut Klein, ∃ j, Nonempty (Klein ⋊[φ] H ≃* model j) := by
  obtain ⟨A, hA, δ, ⟨e⟩⟩ := order_fifty_four_split H hH
  obtain ⟨I, hI, model, hcard, hcover⟩ := exists_klein_action_models_with_odd_sign hA δ
  refine ⟨I, hI, model, hcard, fun φ => ?_⟩
  let ψ := (MulAut.congr (MulEquiv.refl Klein)).toMonoidHom.comp (φ.comp e.symm.toMonoidHom)
  obtain ⟨j, ⟨u⟩⟩ := hcover ψ
  exact ⟨j, ⟨(SemidirectProduct.congr' (MulEquiv.refl Klein) e).trans u⟩⟩

/-- The normalized involution and the odd character up to inversion give
at most 840 groups in the Klein four split family. -/
theorem g_two_hundred_sixteen_klein_semidirect_le_840 :
    gWith HasKleinFourSemidirectFiftyFour 216 ≤ 840 := by
  classical
  let X := cls '' {H : FiniteGrp.{0} | Nat.card H = 54}
  let : Fintype X := (classes_finite 54).fintype
  let H (x : X) : FiniteGrp.{0} := x.property.choose
  have hH (x : X) : Nat.card (H x) = 54 := x.property.choose_spec.1
  have hCls (x : X) : cls (H x) = x.val := x.property.choose_spec.2
  choose I hI model hcard hmodel using fun x : X =>
    exists_klein_action_models_of_order_fifty_four_with_sign (H := H x) (hH x)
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
    _ ≤ ∑ _x : X, 28 := Finset.sum_le_sum fun x _ => hcard x
    _ = Fintype.card X * 28 := by simp
    _ ≤ 840 := Nat.mul_le_mul_right 28 hcount

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_klein_semidirect_le_840' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_klein_semidirect_le_840
