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

/-- A normal subgroup of order three with a complement satisfying a given property. -/
def HasNormalThreeWithComplement (R : FiniteGrp.{0} → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ N P : Subgroup G, N.Normal ∧ Nat.card N = 3 ∧ N.IsComplement' P ∧ R (FiniteGrp.of P)

/-- At order `3 * 2^a`, a normal subgroup of order three has a complement. -/
theorem hasNormalThree_with_complement {a : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = 3 * 2 ^ a) (hthree : HasNormalThree G) :
    HasNormalThreeWithComplement (fun _ => True) G := by
  obtain ⟨N, hNnormal, hN⟩ := hthree
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  have hP : Nat.card P = 2 ^ a :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := a) (k := 3)
      (hG.trans (Nat.mul_comm 3 (2 ^ a))) (by decide)).1
  have hc : N.IsComplement' (P : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG])
      (by rw [hN, hP]; exact (by decide : Nat.Coprime 3 2).pow_right a)
  exact ⟨N, P, hNnormal, hN, hc, trivial⟩

/-- A cover of the marked complements satisfying the property bounds the
corresponding normal Sylow-three extensions. -/
theorem normal_three_two_power_classes_le_of_restricted_marked_cover {I : Type} [Finite I] {a : ℕ}
    (R : FiniteGrp.{0} → Prop) (M : I → FiniteGrp.{0}) (mark : ∀ j, M j →* CentralTwo)
    (hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → R P → ∀ φ : P →* CentralTwo,
      ∃ j, ∃ e : P ≃* M j, ∀ x, mark j (e x) = φ x) :
    gWith (HasNormalThreeWithComplement R) (3 * 2 ^ a) ≤ Nat.card I := by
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
  let act (j : I) := μ.symm.toMonoidHom.comp (mark j)
  let (P : Type) [Group P] [Finite P] (φ : P →* MulAut (CyclicPrime 3)) :
      Finite (CyclicPrime 3 ⋊[φ] P) := Finite.of_equiv (CyclicPrime 3 × P)
        SemidirectProduct.equivProd.symm
  let code (j : I) := cls (FiniteGrp.of (CyclicPrime 3 ⋊[act j] (M j)))
  have hsub : classesWith (HasNormalThreeWithComplement R) (3 * 2 ^ a) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, N, P, hNnormal, hN, hc, hR⟩, rfl⟩
    let : N.Normal := hNnormal
    have hP : Nat.card P = 2 ^ a := by
      have hcard := hc.card_mul_card
      rw [hN, hG] at hcard
      exact Nat.mul_left_cancel (by decide : 0 < 3) hcard
    let eN : N ≃* CyclicPrime 3 := mulEquivOfPrimeCardEq hN hThree
    let φ := N.normalizerMonoidHom.comp
      (Subgroup.inclusion (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from
        N.normalizer_eq_top ▸ le_top))
    let φ' := (MulAut.congr eN).toMonoidHom.comp
      (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
    let f := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
    obtain ⟨j, e, he⟩ := hcover (FiniteGrp.of P) hP hR (μ.toMonoidHom.comp φ')
    let e' : P ≃* M j := e
    have hmark (x : P) : mark j (e' x) = μ (φ' x) := he x
    have hact (x : P) : act j (e' x) = φ' x :=
      μ.injective (by simpa only [act, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using hmark x)
    let m := SemidirectProduct.congr (φ₁ := φ') (φ₂ := act j)
      (MulEquiv.refl (CyclicPrime 3)) e' fun x => by
        rw [hact]
        exact MulEquiv.ext fun _ => rfl
    exact ⟨j, (cls_eq_iff _ _).2 ⟨(f.trans m).symm⟩⟩
  calc
    gWith (HasNormalThreeWithComplement R) (3 * 2 ^ a) ≤ (Set.range code).ncard := Set.ncard_le_ncard hsub (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

/-- A family covering all complements of order `2^a` and their binary characters
bounds the number of groups of order `3 * 2^a` with a normal Sylow three subgroup. -/
theorem normal_three_two_power_classes_le_of_marked_cover {I : Type} [Finite I] {a : ℕ}
    (M : I → FiniteGrp.{0}) (mark : ∀ j, M j →* CentralTwo)
    (hcover : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 2 ^ a → ∀ φ : P →* CentralTwo,
      ∃ j, ∃ e : P ≃* M j, ∀ x, mark j (e x) = φ x) :
    gWith HasNormalThree (3 * 2 ^ a) ≤ Nat.card I := by
  have hsub : classesWith HasNormalThree (3 * 2 ^ a) ⊆
      classesWith (HasNormalThreeWithComplement (fun _ => True)) (3 * 2 ^ a) := by
    rintro _ ⟨G, ⟨hG, hthree⟩, rfl⟩
    exact ⟨G, ⟨hG, hasNormalThree_with_complement hG hthree⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    (normal_three_two_power_classes_le_of_restricted_marked_cover (fun _ => True) M mark
      (fun P hP _ => hcover P hP))

end Erdos1160
