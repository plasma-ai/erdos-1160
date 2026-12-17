module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.CyclicNineEightActions
import Erdos1160.NineCubeRoots
import Erdos1160.OrderTwentyFourNormalTwoActions
import Erdos1160.PrimeCubeQuotient
import Erdos1160.TernaryEightConjugacy

/-!
# Order 216 split over a kernel of order nine

The normal Sylow two subgroup of the order-twenty-four complement gives
an action restriction on one of the five groups of order eight.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Plane := Multiplicative (ZMod 3 × ZMod 3)

/-- At most 1,632 model groups cover these split extensions of groups of
order nine by groups of order twenty-four with normal Sylow two. -/
theorem exists_order_nine_complement_twenty_four_normal_two_models :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}), Nat.card M ≤ 1632 ∧
      ∀ (N H : Type) [Group N] [Finite N] [Group H] [Finite H],
        Nat.card N = 9 → Nat.card H = 24 →
          (∃ P : Subgroup H, P.Normal ∧ Nat.card P = 8) →
            ∀ φ : H →* MulAut N, ∃ i, Nonempty ((N ⋊[φ] H) ≃* model i) := by
  let : Finite (MulAut Nine) := Finite.of_injective (fun e : MulAut Nine => (e : Nine → Nine))
    DFunLike.coe_injective
  let C (i : Fin 5) := OrderEightParent i →* MulAut Nine
  let (i : Fin 5) : Finite (C i) := Finite.of_injective
    (fun f : C i => (f : OrderEightParent i → MulAut Nine)) DFunLike.coe_injective
  have hC : Nat.card (Σ i, C i) ≤ 22 := by
    rw [Nat.card_sigma]
    exact sum_card_order_eight_actions_on_cyclic_nine_le
  obtain ⟨MC, _, modelC, hMC, hCovC⟩ := exists_models_order_twenty_four_normal_eight_actions
    Nine C (fun _ f => f) (fun _ φ => ⟨φ, 1, by ext x y; rfl⟩)
  obtain ⟨I, hIFinite, rep, hI, hRep⟩ := exists_conjugacy_chart_ternary_plane_order_eight
  let : ∀ i, Finite (I i) := hIFinite
  obtain ⟨ME, _, modelE, hME, hCovE⟩ :=
    exists_models_order_twenty_four_normal_eight_actions Plane I rep hRep
  let model : MC ⊕ ME → FiniteGrp.{0} := Sum.elim modelC modelE
  refine ⟨MC ⊕ ME, inferInstance, model, ?_, ?_⟩
  · rw [Nat.card_sum]
    exact Nat.add_le_add
      (hMC.trans (Nat.mul_le_mul (Nat.mul_le_mul_right 2 hC) card_cubing_to_one_aut_cyclic_nine_le))
      (hME.trans (Nat.mul_le_mul (Nat.mul_le_mul_right 2 hI) card_cubing_to_one_aut_ternary_plane_le))
  intro N H _ _ _ _ hN hH hP φ
  rcases mulEquiv_prime_square_models Nat.prime_three hN with h | h
  · obtain ⟨e⟩ := h
    let ψ := (MulAut.congr e).toMonoidHom.comp (φ.comp (MulEquiv.refl H).symm.toMonoidHom)
    obtain ⟨i, ⟨u⟩⟩ := hCovC H hH hP ψ
    exact ⟨Sum.inl i, ⟨(SemidirectProduct.congr' e (MulEquiv.refl H)).trans u⟩⟩
  · obtain ⟨e⟩ := h
    let ψ := (MulAut.congr e).toMonoidHom.comp (φ.comp (MulEquiv.refl H).symm.toMonoidHom)
    obtain ⟨i, ⟨u⟩⟩ := hCovE H hH hP ψ
    exact ⟨Sum.inr i, ⟨(SemidirectProduct.congr' e (MulEquiv.refl H)).trans u⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_order_nine_complement_twenty_four_normal_two_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order_nine_complement_twenty_four_normal_two_models
