module

public import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.SylowCore

/-!
# Explicit complements of order 48 with normal Sylow three
-/

@[expose] public section

namespace Erdos1160

noncomputable def orderFortyEightModelAction (j : Fin 42) :
    OrderSixteenMarkedRep j →* MulAut (CyclicPrime 3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hThree : Nat.card (CyclicPrime 3) = 3 := by simp [CyclicPrime]
  have hTwo : Nat.card CentralTwo = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, hThree]
    decide
  exact (mulEquivOfPrimeCardEq hAut hTwo).symm.toMonoidHom.comp (orderSixteenMarkedCharacter j)

abbrev OrderFortyEightThreeModel (j : Fin 42) :=
  CyclicPrime 3 ⋊[orderFortyEightModelAction j] OrderSixteenMarkedRep j

instance (j : Fin 42) : Finite (OrderFortyEightThreeModel j) :=
  Finite.of_equiv (CyclicPrime 3 × OrderSixteenMarkedRep j) SemidirectProduct.equivProd.symm

/-- The binary marked chart of order sixteen supplies models of order 48. -/
theorem order_forty_eight_three_models (G : FiniteGrp.{0}) (hG : Nat.card G = 48)
    (hNormal : HasNormalThree G) : ∃ j : Fin 42, Nonempty (G ≃* OrderFortyEightThreeModel j) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hThree : Nat.card (CyclicPrime 3) = 3 := by simp [CyclicPrime]
  have hTwo : Nat.card CentralTwo = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, hThree]
    decide
  let μ : MulAut (CyclicPrime 3) ≃* CentralTwo := mulEquivOfPrimeCardEq hAut hTwo
  obtain ⟨N, hNnormal, hN⟩ := hNormal
  let : N.Normal := hNnormal
  let P : Sylow 2 G := Classical.choice inferInstance
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 3) hG (by decide)).1
  have hc : N.IsComplement' (P : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
  let eN : N ≃* CyclicPrime 3 := mulEquivOfPrimeCardEq hN hThree
  let φ := N.normalizerMonoidHom.comp
    (Subgroup.inclusion (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from
      N.normalizer_eq_top ▸ le_top))
  let φ' := (MulAut.congr eN).toMonoidHom.comp (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
  let f := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
    (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
  obtain ⟨j, e, he⟩ := order_sixteen_marked_cover P hP (μ.toMonoidHom.comp φ')
  have hact (x : P) : orderFortyEightModelAction j (e x) = φ' x :=
    μ.injective (by simpa only [orderFortyEightModelAction, μ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using he x)
  let m := SemidirectProduct.congr (φ₁ := φ') (φ₂ := orderFortyEightModelAction j)
    (MulEquiv.refl (CyclicPrime 3)) e fun x => by
      rw [hact]
      exact MulEquiv.ext fun _ => rfl
  exact ⟨j, ⟨f.trans m⟩⟩

end Erdos1160
