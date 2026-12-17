module

public import Erdos1160.NormalPrime
public import Erdos1160.CentralTwoCoordinates
import Erdos1160.SylowCore

/-!
# Counting normal Sylow-three extensions by marked complements

The automorphism group of a cyclic group of order three has order two.
A complement and its binary character therefore determine the semidirect product.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A family covering all order-sixteen groups with binary characters bounds the
number of order-forty-eight groups with a normal Sylow three subgroup. -/
theorem normal_three_forty_eight_classes_le_of_marked_cover {n : ℕ}
    (M : Fin n → FiniteGrp.{0}) (mark : ∀ j, M j →* CentralTwo)
    (hcover : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 16 → ∀ φ : P →* CentralTwo,
      ∃ j, ∃ e : P ≃* M j, ∀ x, mark j (e x) = φ x) :
    gWith HasNormalThree 48 ≤ n := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hThree : Nat.card (CyclicPrime 3) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hTwo : Nat.card CentralTwo = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, hThree]
    decide
  let μ : MulAut (CyclicPrime 3) ≃* CentralTwo := mulEquivOfPrimeCardEq hAut hTwo
  let act (j : Fin n) := μ.symm.toMonoidHom.comp (mark j)
  let (P : Type) [Group P] [Finite P] (φ : P →* MulAut (CyclicPrime 3)) :
      Finite (CyclicPrime 3 ⋊[φ] P) := Finite.of_equiv (CyclicPrime 3 × P)
        SemidirectProduct.equivProd.symm
  let code (j : Fin n) := cls (FiniteGrp.of (CyclicPrime 3 ⋊[act j] (M j)))
  have hsub : classesWith HasNormalThree 48 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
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
    let φ' := (MulAut.congr eN).toMonoidHom.comp
      (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
    let f := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
    obtain ⟨j, e, he⟩ := hcover P hP (μ.toMonoidHom.comp φ')
    have hact (x : P) : act j (e x) = φ' x :=
      μ.injective (by simpa only [act, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using he x)
    let m := SemidirectProduct.congr (φ₁ := φ') (φ₂ := act j)
      (MulEquiv.refl (CyclicPrime 3)) e fun x => by
        rw [hact]
        exact MulEquiv.ext fun _ => rfl
    exact ⟨j, (cls_eq_iff _ _).2 ⟨(f.trans m).symm⟩⟩
  calc
    gWith HasNormalThree 48 ≤ (Set.range code).ncard := Set.ncard_le_ncard hsub (Set.finite_range code)
    _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = n := Nat.card_fin n

end Erdos1160
