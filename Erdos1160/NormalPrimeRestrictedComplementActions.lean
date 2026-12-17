module

public import Erdos1160.NormalPrime
import all Erdos1160.NormalPrime

/-!
# Counting a normal prime family with restricted complements
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A bound on the actions per complement and a restricted complement cover
bound the given normal prime-order family. -/
theorem normal_prime_classes_le_of_restricted_complement_actions (p m B : ℕ) [Fact p.Prime]
    (P₀ Q₀ : FiniteGrp.{0} → Prop) (hcop : p.Coprime m)
    (hrestrict : ∀ (G : FiniteGrp.{0}) (N K : Subgroup G),
      Nat.card G = p * m → P₀ G → N.Normal → Nat.card N = p → N.IsComplement' K →
        Q₀ (FiniteGrp.of K))
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = m → Q₀ P →
      Nat.card (P →* MulAut (CyclicPrime p)) ≤ B) :
    gWith (fun G => HasNormalPrime p G ∧ P₀ G) (p * m) ≤ B * gWith Q₀ m := by
  classical
  let A := classesWith Q₀ m
  let : Finite A := (classesWith_finite Q₀ m).to_subtype
  let : Fintype A := Fintype.ofFinite A
  have hrep (c : A) : ∃ P : FiniteGrp.{0}, Nat.card P = m ∧ Q₀ P ∧ cls P = c := by
    obtain ⟨P, ⟨hP, hQ⟩, hPc⟩ := c.property
    exact ⟨P, hP, hQ, hPc⟩
  choose P hP hQ hPc using hrep
  let : Finite (MulAut (CyclicPrime p)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime p) => (e : CyclicPrime p → CyclicPrime p)) DFunLike.coe_injective
  let (c : A) : Finite (P c →* MulAut (CyclicPrime p)) := Finite.of_injective
    (fun φ : P c →* MulAut (CyclicPrime p) => (φ : P c → MulAut (CyclicPrime p))) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut (CyclicPrime p)) : Finite (CyclicPrime p ⋊[φ] D) :=
    Finite.of_equiv (CyclicPrime p × D) SemidirectProduct.equivProd.symm
  let S := Σ c : A, P c →* MulAut (CyclicPrime p)
  let code (t : S) := cls (FiniteGrp.of (CyclicPrime p ⋊[t.2] (P t.1)))
  have hcover : classesWith (fun G => HasNormalPrime p G ∧ P₀ G) (p * m) ⊆ Set.range code := by
    rintro c ⟨G, ⟨hG, ⟨N, hNor, hN⟩, h₀⟩, hcls⟩
    let : N.Normal := hNor
    have hidx : N.index = m := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      exact Nat.mul_left_cancel (Fact.out : p.Prime).pos h
    have hcopN : Nat.Coprime (Nat.card N) N.index := by
      rw [hN, hidx]
      exact hcop
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcopN
    let H := FiniteGrp.of K
    have hH : Nat.card H = m := hK.symm.index_eq_card.symm.trans hidx
    let d : A := ⟨cls H, ⟨H, ⟨hH, hrestrict G N K hG h₀ hNor hN hK⟩, rfl⟩⟩
    obtain ⟨eK⟩ := (cls_eq_iff H (P d)).1 (hPc d).symm
    let eN : N ≃* CyclicPrime p := mulEquivOfPrimeCardEq hN (card_cyclicPrime p)
    have hnormalizes : K ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    let ψ := (MulAut.congr eN).toMonoidHom.comp (φ.comp eK.symm.toMonoidHom)
    let e := (SemidirectProduct.mulEquivSubgroup hK).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN eK)
    refine ⟨⟨d, ψ⟩, ?_⟩
    exact ((cls_eq_iff (FiniteGrp.of (CyclicPrime p ⋊[ψ] (P d))) G).2 ⟨e.symm⟩).trans hcls
  change (classesWith (fun G => HasNormalPrime p G ∧ P₀ G) (p * m)).ncard ≤ _
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card S := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := code))
    _ = ∑ c : A, Nat.card (P c →* MulAut (CyclicPrime p)) := Nat.card_sigma
    _ ≤ ∑ _ : A, B := Finset.sum_le_sum fun c _ => hB (P c) (hP c) (hQ c)
    _ = B * gWith Q₀ m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
      rfl

end Erdos1160

/--
info: 'Erdos1160.normal_prime_classes_le_of_restricted_complement_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_prime_classes_le_of_restricted_complement_actions
