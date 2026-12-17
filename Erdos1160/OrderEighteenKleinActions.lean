module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.CyclicPrimePowerAction
import Erdos1160.ElementaryTwoActions
import Erdos1160.KleinOddActions
import Erdos1160.KleinTwoActions
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Actions of groups of order eighteen on the Klein four group

A homomorphism from a semidirect product is determined by its restrictions
to the kernel and the complement. The order-eighteen models then give a
finite family covering the resulting semidirect products of order seventy-two.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Plane := Multiplicative (ZMod 3 × ZMod 3)
private abbrev Two := Multiplicative (ZMod 2)

private theorem card_hom_semidirect_le {N Q A : Type} [Group N] [Group Q] [Group A]
    [Finite N] [Finite Q] [Finite A]
    (φ : Q →* MulAut N) :
    Nat.card (N ⋊[φ] Q →* A) ≤ Nat.card (N →* A) * Nat.card (Q →* A) := by
  let (D : Type) [Group D] [Finite D] : Finite (D →* A) := Finite.of_injective
    (fun f : D →* A => (f : D → A)) DFunLike.coe_injective
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun f : N ⋊[φ] Q →* A => (f.comp SemidirectProduct.inl, f.comp SemidirectProduct.inr)) ?_
  intro f g h
  exact SemidirectProduct.hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem card_sigma_le {I : Type} [Fintype I] (F : I → Type) [∀ i, Finite (F i)]
    {b : ℕ} (h : ∀ i, Nat.card (F i) ≤ b) : Nat.card (Sigma F) ≤ Nat.card I * b := by
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  calc
    ∑ i, Nat.card (F i) ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card I * b := by simp

/-- At most 132 model groups cover semidirect products of the Klein four
group by groups of order eighteen. -/
theorem exists_order_eighteen_klein_action_models :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}), Nat.card M ≤ 132 ∧
      ∀ (H : Type) [Group H] [Finite H], Nat.card H = 18 →
        ∀ φ : H →* MulAut (Multiplicative (ZMod 2 × ZMod 2)),
          ∃ i, Nonempty ((Multiplicative (ZMod 2 × ZMod 2) ⋊[φ] H) ≃* model i) := by
  have hTwo := card_klein_four_actions_of_cyclic_two_le_four
  let (D : Type) [Group D] [Finite D] : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let (D A : Type) [Group D] [Group A] [Finite D] [Finite A] : Finite (D →* A) :=
    Finite.of_injective (fun f : D →* A => (f : D → A)) DFunLike.coe_injective
  let (D Q : Type) [Group D] [Group Q] [Finite D] [Finite Q]
      (φ : Q →* MulAut D) : Finite (D ⋊[φ] Q) :=
    Finite.of_equiv (D × Q) SemidirectProduct.equivProd.symm
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨rep, hrep⟩ := exists_representatives_plane_two_actions (p := 3) (by decide)
  let CyclicActions := Two →* MulAut Nine
  let CyclicFamily (a : CyclicActions) := (Nine ⋊[a] Two) →* MulAut Klein
  let PlaneFamily (i : Fin 3) := (Plane ⋊[rep i] Two) →* MulAut Klein
  let M := (Sigma CyclicFamily) ⊕ (Sigma PlaneFamily)
  let model : M → FiniteGrp.{0}
    | Sum.inl ⟨a, f⟩ => FiniteGrp.of (Klein ⋊[f] (Nine ⋊[a] Two))
    | Sum.inr ⟨i, f⟩ => FiniteGrp.of (Klein ⋊[f] (Plane ⋊[rep i] Two))
  refine ⟨M, inferInstance, model, ?_, ?_⟩
  · let : Fintype CyclicActions := Fintype.ofFinite _
    have hCyclic : Nat.card CyclicActions ≤ 2 :=
      card_cyclic_prime_pow_actions_le Nat.prime_three (by decide) (by decide : 0 < 2)
    have hCyclicFamily : Nat.card (Sigma CyclicFamily) ≤ 24 := by
      refine (card_sigma_le CyclicFamily (b := 12) fun a => ?_).trans ?_
      · exact (card_hom_semidirect_le a).trans
          (Nat.mul_le_mul card_klein_four_actions_of_cyclic_nine_le_three hTwo)
      · exact Nat.mul_le_mul_right 12 hCyclic
    have hPlaneFamily : Nat.card (Sigma PlaneFamily) ≤ 108 := by
      refine (card_sigma_le PlaneFamily (b := 36) fun i => ?_).trans ?_
      · exact (card_hom_semidirect_le (rep i)).trans
          (Nat.mul_le_mul card_klein_four_actions_of_elementary_nine_le_nine hTwo)
      · rw [Nat.card_fin]
    change Nat.card ((Sigma CyclicFamily) ⊕ (Sigma PlaneFamily)) ≤ 132
    rw [Nat.card_sum]
    exact Nat.add_le_add hCyclicFamily hPlaneFamily
  · intro H _ _ hH f
    rcases order_twice_prime_square_models Nat.prime_three (by decide) H hH with
      ⟨a, ⟨e⟩⟩ | ⟨a, ⟨e⟩⟩
    · refine ⟨Sum.inl ⟨a, _⟩, ⟨SemidirectProduct.congr' (MulEquiv.refl Klein) e⟩⟩
    · obtain ⟨i, ⟨e'⟩⟩ := hrep a
      refine ⟨Sum.inr ⟨i, _⟩, ⟨SemidirectProduct.congr' (MulEquiv.refl Klein) (e.trans e')⟩⟩

/-- info: 'Erdos1160.exists_order_eighteen_klein_action_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_order_eighteen_klein_action_models

end Erdos1160
