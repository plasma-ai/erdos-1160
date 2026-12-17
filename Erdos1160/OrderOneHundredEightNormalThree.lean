module

public import Erdos1160.OrderFourAndSix
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The normal Sylow three case at order one hundred eight

A normal subgroup of order twenty-seven has a complement of order four.
The two models of order four give the two kinds of actions to count.
-/

@[expose] public section

namespace Erdos1160

/-- A group of order 108 with a normal subgroup of order 27 is a semidirect product
with a cyclic or Klein four complement. -/
theorem order_one_hundred_eight_normal_three_split (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 108) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 27) :
    ∃ A : FiniteGrp.{0}, Nat.card A = 27 ∧
      ((∃ φ : Multiplicative (ZMod 4) →* MulAut A,
          Nonempty (G ≃* A ⋊[φ] Multiplicative (ZMod 4))) ∨
       (∃ φ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut A,
          Nonempty (G ≃* A ⋊[φ] Multiplicative (ZMod 2 × ZMod 2)))) := by
  have hindex : N.index = 4 := by
    have h := N.card_mul_index
    rw [hN, hG] at h
    omega
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hN, hindex]
    decide
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hKcard : Nat.card K = 4 := hK.symm.index_eq_card.symm.trans hindex
  let e := (SemidirectProduct.mulEquivSubgroup hK).symm
  refine ⟨FiniteGrp.of N, hN, ?_⟩
  change (∃ φ : Multiplicative (ZMod 4) →* MulAut N,
      Nonempty (G ≃* N ⋊[φ] Multiplicative (ZMod 4))) ∨
    (∃ φ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut N,
      Nonempty (G ≃* N ⋊[φ] Multiplicative (ZMod 2 × ZMod 2)))
  rcases order_four_models K hKcard with ⟨⟨eK⟩⟩ | ⟨⟨eK⟩⟩
  · let f := e.trans (SemidirectProduct.congr' (MulEquiv.refl N) eK)
    exact Or.inl ⟨_, ⟨f⟩⟩
  · let f := e.trans (SemidirectProduct.congr' (MulEquiv.refl N) eK)
    exact Or.inr ⟨_, ⟨f⟩⟩

/-- info: 'Erdos1160.order_one_hundred_eight_normal_three_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_one_hundred_eight_normal_three_split

end Erdos1160
