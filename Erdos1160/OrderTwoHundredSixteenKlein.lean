module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.KleinOddActionBound
import all Erdos1160.OrderEighteenKleinActions
import Erdos1160.KleinTwoActions
import Erdos1160.OrderFiftyFour

/-!
# Order two hundred sixteen with a Klein four kernel

An order-fifty-four complement splits over its normal Sylow three subgroup.
The Sylow three subgroup acts by even permutations of the three nonidentity
kernel elements, while the order-two action has at most four possibilities.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open scoped BigOperators

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Two := Multiplicative (ZMod 2)

private theorem card_klein_actions_of_order_fifty_four_le (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 54) : Nat.card (H →* MulAut Klein) ≤ 108 := by
  obtain ⟨A, hA, φ, ⟨e⟩⟩ := order_fifty_four_split H hH
  let : Finite (A ⋊[φ] Two) := Finite.of_equiv (A × Two) SemidirectProduct.equivProd.symm
  let : Finite (MulAut Klein) := Finite.of_injective
    (fun f : MulAut Klein => (f : Klein → Klein)) DFunLike.coe_injective
  let : Finite (A ⋊[φ] Two →* MulAut Klein) := Finite.of_injective
    (fun f : A ⋊[φ] Two →* MulAut Klein => (f : A ⋊[φ] Two → MulAut Klein)) DFunLike.coe_injective
  calc
    _ ≤ Nat.card (A ⋊[φ] Two →* MulAut Klein) := by
      refine Nat.card_le_card_of_injective (fun f : H →* MulAut Klein => f.comp e.symm) ?_
      intro f g h
      apply MonoidHom.ext
      intro x
      have hx := DFunLike.congr_fun h (e x)
      change f (e.symm (e x)) = g (e.symm (e x)) at hx
      simpa only [MulEquiv.symm_apply_apply] using hx
    _ ≤ Nat.card (A →* MulAut Klein) * Nat.card (Two →* MulAut Klein) := card_hom_semidirect_le φ
    _ ≤ 108 := Nat.mul_le_mul (card_klein_four_actions_of_order_twenty_seven_le hA)
      card_klein_four_actions_of_cyclic_two_le_four

/-- A split extension of the Klein four group by a complement of order fifty-four. -/
def HasKleinFourSemidirectFiftyFour (G : FiniteGrp.{0}) : Prop :=
  ∃ H : FiniteGrp.{0}, Nat.card H = 54 ∧
    ∃ φ : H →* MulAut (Multiplicative (ZMod 2 × ZMod 2)),
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2) ⋊[φ] H)

/-- The order-two hundred sixteen models of this form contribute at most 3240 classes. -/
theorem g_two_hundred_sixteen_klein_semidirect_le : gWith HasKleinFourSemidirectFiftyFour 216 ≤ 3240 := by
  classical
  let X := cls '' {H : FiniteGrp.{0} | Nat.card H = 54}
  let : Fintype X := (classes_finite 54).fintype
  let H (x : X) : FiniteGrp.{0} := x.property.choose
  have hH (x : X) : Nat.card (H x) = 54 := x.property.choose_spec.1
  have hCls (x : X) : cls (H x) = x.val := x.property.choose_spec.2
  let : Finite (MulAut Klein) := Finite.of_injective
    (fun f : MulAut Klein => (f : Klein → Klein)) DFunLike.coe_injective
  let (x : X) : Finite (H x →* MulAut Klein) := Finite.of_injective
    (fun f : H x →* MulAut Klein => (f : H x → MulAut Klein)) DFunLike.coe_injective
  let (x : X) (φ : H x →* MulAut Klein) : Finite (Klein ⋊[φ] H x) :=
    Finite.of_equiv (Klein × H x) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, H x →* MulAut Klein) := cls (FiniteGrp.of (Klein ⋊[s.2] H s.1))
  have hcover : classesWith HasKleinFourSemidirectFiftyFour 216 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨_, H', hH', φ, ⟨e⟩⟩, rfl⟩
    let x : X := ⟨cls H', H', hH', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff H' (H x)).mp (hCls x).symm
    let ψ := (MulAut.congr (MulEquiv.refl Klein)).toMonoidHom.comp (φ.comp u.symm.toMonoidHom)
    let v : (Klein ⋊[φ] H') ≃* (Klein ⋊[ψ] H x) :=
      SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl Klein) u
    exact ⟨⟨x, ψ⟩, (cls_eq_iff _ _).mpr ⟨(e.trans v).symm⟩⟩
  have hCount : Fintype.card X ≤ 30 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_fifty_four_le_thirty
  calc
    gWith HasKleinFourSemidirectFiftyFour 216 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Σ x : X, H x →* MulAut Klein) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (H x →* MulAut Klein) := Nat.card_sigma
    _ ≤ ∑ _x : X, 108 := Finset.sum_le_sum fun x _ => card_klein_actions_of_order_fifty_four_le (H x) (hH x)
    _ = Fintype.card X * 108 := by simp
    _ ≤ 3240 := Nat.mul_le_mul_right 108 hCount

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_klein_semidirect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_klein_semidirect_le
