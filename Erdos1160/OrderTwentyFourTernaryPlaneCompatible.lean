module

public import Erdos1160.OrderTwentyFourNontrivialThreeModels
public import Erdos1160.TernaryDiagonalCertificate

import all Erdos1160.OrderTwentyFourNormalTwoActions
import all Erdos1160.TernaryEightActions
import all Erdos1160.TernaryEightConjugacy
import Erdos1160.TernaryOrderEightCertificate

/-!
# Compatible ternary-plane actions of the two order-24 complements

Each matrix for the order-three generator must intertwine the order-eight
restriction with its transform under the specified order-three permutation.
The certified chart records only compatible choices.
-/

@[expose] public section

namespace Erdos1160

private abbrev Plane := Multiplicative TernaryPlane

private def cubeRootColumns (i : Fin 9) : TernaryColumns :=
  decodeTernaryColumns ((![17, 23, 28, 31, 34, 37, 46, 69, 75] : Fin 9 → Fin 81) i)

private theorem cubeRootColumns_cover : ∀ a : TernaryColumns,
    ternaryColumnsPow a 3 = ternaryColumnsId → ∃ j : Fin 9, a = cubeRootColumns j := by
  decide +kernel

private def chartParent (r : Fin 76) : Fin 5 := (ternaryEightRepresentative r).1

private def chartMatrix (r : Fin 76) (x : Fin 8) : TernaryColumns :=
  orderEightActionMatrix (chartParent r) (ternaryEightRepresentative r).2 x

private def compatiblePair (r : Fin 76) (a : Fin 9) : Prop :=
  (chartParent r = 2 ∨ chartParent r = 4) ∧ ∀ x : Fin 8,
    ternaryColumnsComp (cubeRootColumns a) (chartMatrix r x) =
      ternaryColumnsComp (chartMatrix r (orderEightThreeStep (chartParent r) x)) (cubeRootColumns a)

private instance (r : Fin 76) (a : Fin 9) : Decidable (compatiblePair r a) := by
  unfold compatiblePair
  infer_instance

private abbrev CompatiblePair := {p : Fin 76 × Fin 9 // compatiblePair p.1 p.2}

private theorem card_compatiblePair : Nat.card CompatiblePair = 29 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem actionColumns_compatibility (i : Fin 5)
    (φ : OrderTwentyFourThreeModel i →* MulAut Plane) (x : OrderEightParent i) :
    ternaryColumnsComp (actionColumnsOf φ (SemidirectProduct.inr threeGenerator))
      (actionColumnsOf φ (SemidirectProduct.inl x)) =
    ternaryColumnsComp (actionColumnsOf φ (SemidirectProduct.inl (orderEightThreeStep i x)))
      (actionColumnsOf φ (SemidirectProduct.inr threeGenerator)) := by
  rw [← actionColumnsOf_mul, ← actionColumnsOf_mul]
  congr 1
  simp only [show threeGenerator = Multiplicative.ofAdd 1 from rfl]
  rw [← orderEightThreeAction_generator, SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]

/-- At most 29 compatible matrix pairs are needed for actions on the
ternary plane by order-24 complements with nonnormal Sylow three. -/
theorem exists_order_twenty_four_ternary_plane_compatible_models :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}), Nat.card M ≤ 29 ∧
      ∀ (H : Type) [Group H] [Finite H], Nat.card H = 24 →
        (∃ P : Subgroup H, P.Normal ∧ Nat.card P = 8) →
          (¬ ∃ Q : Subgroup H, Q.Normal ∧ Nat.card Q = 3) →
          ∀ φ : H →* MulAut (Multiplicative TernaryPlane),
            ∃ i, Nonempty (((Multiplicative TernaryPlane) ⋊[φ] H) ≃* model i) := by
  classical
  let (i : Fin 5) (φ : OrderTwentyFourThreeModel i →* MulAut Plane) :
      Finite (Plane ⋊[φ] OrderTwentyFourThreeModel i) :=
    Finite.of_equiv (Plane × OrderTwentyFourThreeModel i) SemidirectProduct.equivProd.symm
  let Spec (s : CompatiblePair) (f : OrderTwentyFourThreeModel (chartParent s.val.1) →* MulAut Plane) : Prop :=
    (∀ x : Fin 8, actionColumnsOf f (SemidirectProduct.inl x) = chartMatrix s.val.1 x) ∧
      actionColumnsOf f (SemidirectProduct.inr threeGenerator) = cubeRootColumns s.val.2
  let decode (s : CompatiblePair) : OrderTwentyFourThreeModel (chartParent s.val.1) →* MulAut Plane :=
    if h : ∃ φ, Spec s φ then h.choose else 1
  let model (s : CompatiblePair) := FiniteGrp.of (Plane ⋊[decode s] OrderTwentyFourThreeModel (chartParent s.val.1))
  have hDecode (s : CompatiblePair) (f : OrderTwentyFourThreeModel (chartParent s.val.1) →* MulAut Plane)
      (hf : Spec s f) : decode s = f := by
    have h : ∃ φ, Spec s φ := ⟨f, hf⟩
    change (if h' : ∃ φ, Spec s φ then h'.choose else 1) = f
    rw [dite_eq_left h]
    have hg := h.choose_spec
    apply SemidirectProduct.hom_ext
    · apply action_eq_of_actionColumns_eq
      intro x
      exact (hg.1 x).trans (hf.1 x).symm
    · apply action_eq_of_actionColumns_eq
      intro x
      obtain ⟨j, rfl⟩ := three_generator_cover x
      rw [actionColumnsOf_pow, actionColumnsOf_pow]
      rw [show actionColumnsOf (h.choose.comp SemidirectProduct.inr) threeGenerator = cubeRootColumns s.val.2 from hg.2,
        show actionColumnsOf (f.comp SemidirectProduct.inr) threeGenerator = cubeRootColumns s.val.2 from hf.2]
  refine ⟨CompatiblePair, inferInstance, model, card_compatiblePair.le, ?_⟩
  intro H _ _ hH hP hno φ
  obtain ⟨⟨i, hi⟩, ⟨eH⟩⟩ := order_twenty_four_nontrivial_three_models H hH hP hno
  let f : OrderTwentyFourThreeModel i →* MulAut Plane := φ.comp eH.symm.toMonoidHom
  let ρ : OrderEightParent i →* MulAut Plane := f.comp SemidirectProduct.inl
  let t (j : Fin 3) := actionColumnsOf ρ (orderEightGen i j)
  have ht (x : OrderEightParent i) : actionColumnsOf ρ x = orderEightActionMatrix i t x :=
    actionColumnsOf_orderEightMatrix i ρ x
  have hOne : orderEightActionMatrix i t (0 : Fin 8) = ternaryColumnsId :=
    (ht 1).symm.trans (actionColumnsOf_one ρ)
  have hMul (x y : OrderEightParent i) : orderEightActionMatrix i t (x * y) =
      ternaryColumnsComp (orderEightActionMatrix i t x) (orderEightActionMatrix i t y) := by
    rw [← ht (x * y), ← ht x, ← ht y, actionColumnsOf_mul]
  have hGen (j : Fin 3) : orderEightActionMatrix i t (orderEightGen i j) = t j :=
    (ht (orderEightGen i j)).symm
  obtain ⟨r, hr, s, hs, h⟩ := ternaryEightCoverage i t ⟨hOne, hMul⟩ hGen
  change chartParent r = i at hr
  subst i
  obtain ⟨e, he⟩ := action_columns_of_conjugate ρ (chartMatrix r) s hs (by
    intro x
    rw [ht]
    exact h x)
  let ψ : OrderTwentyFourThreeModel (chartParent r) →* MulAut Plane := (MulAut.congr e).toMonoidHom.comp f
  have hψ (x : Fin 8) : actionColumnsOf ψ (SemidirectProduct.inl x) = chartMatrix r x := he x
  have hcube : ternaryColumnsPow (actionColumnsOf ψ (SemidirectProduct.inr threeGenerator)) 3 =
      ternaryColumnsId := by
    rw [← actionColumnsOf_pow, ← map_pow, show threeGenerator ^ 3 = 1 by decide +kernel,
      map_one, actionColumnsOf_one]
  obtain ⟨a, ha⟩ := cubeRootColumns_cover _ hcube
  have hc : compatiblePair r a := by
    refine ⟨hi, fun x => ?_⟩
    simpa only [hψ, ha] using actionColumns_compatibility (chartParent r) ψ x
  let u : CompatiblePair := ⟨(r, a), hc⟩
  refine ⟨u, ?_⟩
  change Nonempty (Plane ⋊[φ] H ≃* Plane ⋊[decode u] OrderTwentyFourThreeModel (chartParent r))
  rw [hDecode u ψ ⟨hψ, ha⟩]
  exact ⟨SemidirectProduct.congr' e eH⟩

end Erdos1160
