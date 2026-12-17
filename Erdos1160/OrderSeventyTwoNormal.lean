module

public import Erdos1160.Classes
import Erdos1160.CyclicNineEightActions
import Erdos1160.OrderEightEncoding
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.TernaryEightActions
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Order seventy-two with a normal subgroup of order nine

Schur-Zassenhaus gives a complement of order eight. The order-nine group is
cyclic or elementary abelian, and the complement belongs to the five encoded
models of order eight.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open scoped BigOperators

namespace Erdos1160

private abbrev Nine := Multiplicative (ZMod 9)
private abbrev PlaneGroup := Multiplicative (ZMod 3 × ZMod 3)

private theorem normal_nine_models_seventy_two (G : FiniteGrp.{0}) (hG : Nat.card G = 72)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 9) :
    (∃ (i : Fin 5) (φ : OrderEightParent i →* MulAut Nine),
      Nonempty (G ≃* Nine ⋊[φ] (OrderEightParent i))) ∨
    (∃ (i : Fin 5) (φ : OrderEightParent i →* MulAut PlaneGroup),
      Nonempty (G ≃* PlaneGroup ⋊[φ] (OrderEightParent i))) := by
  have hIdx : N.index = 8 := by
    have h := N.card_mul_index
    rw [hN, hG] at h
    omega
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hN, hIdx]
    decide
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQc : Nat.card Q = 8 := hQ.symm.index_eq_card.symm.trans hIdx
  obtain ⟨i, ⟨eQ⟩⟩ := order_eight_encoded_models Q hQc
  let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
  rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with h | h
  · obtain ⟨eN⟩ := h
    exact Or.inl ⟨i, _, ⟨e.trans (SemidirectProduct.congr' eN eQ)⟩⟩
  · obtain ⟨eN⟩ := h
    exact Or.inr ⟨i, _, ⟨e.trans (SemidirectProduct.congr' eN eQ)⟩⟩

/-- At most ninety-eight isomorphism classes of groups of order seventy-two
have a normal subgroup of order nine. -/
theorem gWith_normal_nine_seventy_two_le_ninety_eight :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 72 ≤ 98 := by
  obtain ⟨rep, hRep⟩ := exists_representatives_ternary_plane_eight_actions
  let : Finite (MulAut Nine) := Finite.of_injective
    (fun e : MulAut Nine => (e : Nine → Nine)) DFunLike.coe_injective
  let (i : Fin 5) : Finite (OrderEightParent i →* MulAut Nine) := Finite.of_injective
    (fun φ : OrderEightParent i →* MulAut Nine => (φ : OrderEightParent i → MulAut Nine))
    DFunLike.coe_injective
  let (i : Fin 5) (φ : OrderEightParent i →* MulAut Nine) :
      Finite (Nine ⋊[φ] (OrderEightParent i)) :=
    Finite.of_equiv (Nine × OrderEightParent i) SemidirectProduct.equivProd.symm
  let M := (Σ i : Fin 5, OrderEightParent i →* MulAut Nine) ⊕ Fin 76
  let model : M → FiniteGrp.{0}
    | Sum.inl ⟨i, φ⟩ => FiniteGrp.of (Nine ⋊[φ] (OrderEightParent i))
    | Sum.inr r => rep r
  let P (G : FiniteGrp.{0}) : Prop := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 72 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, N, hNor, hN⟩, rfl⟩
    let : N.Normal := hNor
    rcases normal_nine_models_seventy_two G hG N hN with ⟨i, φ, h⟩ | ⟨i, φ, ⟨e⟩⟩
    · exact ⟨Sum.inl ⟨i, φ⟩, ((cls_eq_iff G _).mpr h).symm⟩
    · obtain ⟨r, ⟨f⟩⟩ := hRep i φ
      exact ⟨Sum.inr r, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩
  change (classesWith P 72).ncard ≤ 98
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 98 := by
      rw [Nat.card_sum, Nat.card_sigma, Nat.card_fin]
      exact Nat.add_le_add_right sum_card_order_eight_actions_on_cyclic_nine_le 76

/-- info: 'Erdos1160.gWith_normal_nine_seventy_two_le_ninety_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_nine_seventy_two_le_ninety_eight

end Erdos1160
