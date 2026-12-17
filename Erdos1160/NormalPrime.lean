module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Count groups with a normal Sylow subgroup of prime order

A normal subgroup of prime order has a complement in a group of coprime
index. For each complement, its actions on the cyclic prime-order group
give at most as many isomorphism classes as the order of the complement.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The standard cyclic group of order `p` for positive `p`. -/
abbrev CyclicPrime (p : ℕ) : Type := Multiplicative (ZMod p)

/-- Existence of a normal subgroup of order `p`. -/
def HasNormalPrime (p : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p

private theorem card_cyclicPrime (p : ℕ) : Nat.card (CyclicPrime p) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Actions on a cyclic group of prime order give linearly independent
multiplicative characters over its prime field. -/
theorem card_actions_on_prime_le (p : ℕ) [Fact p.Prime]
    (P : Type) [Group P] [Finite P] :
    Nat.card (P →* MulAut (CyclicPrime p)) ≤ Nat.card P := by
  classical
  let : IsCyclic (CyclicPrime p) := isCyclic_of_prime_card (card_cyclicPrime p)
  let : Fact (Nat.Prime (Nat.card (CyclicPrime p))) :=
    ⟨by simpa only [card_cyclicPrime] using (Fact.out : p.Prime)⟩
  let e := IsCyclic.mulAutMulEquiv (CyclicPrime p)
  let encode (φ : P →* MulAut (CyclicPrime p)) : P →* ZMod (Nat.card (CyclicPrime p)) :=
    (Units.coeHom (ZMod (Nat.card (CyclicPrime p)))).comp (e.toMonoidHom.comp φ)
  have hi : Function.Injective encode := by
    intro φ ψ h
    exact MonoidHom.ext fun x => e.injective (Units.val_injective (DFunLike.congr_fun h x))
  let : Fintype P := Fintype.ofFinite P
  let : Finite (P →* MulAut (CyclicPrime p)) := Finite.of_injective
    (fun φ : P →* MulAut (CyclicPrime p) => (encode φ : P → ZMod (Nat.card (CyclicPrime p)))) (DFunLike.coe_injective.comp hi)
  let : Fintype (P →* MulAut (CyclicPrime p)) := Fintype.ofFinite _
  have hli := (linearIndependent_monoidHom P (ZMod (Nat.card (CyclicPrime p)))).comp encode hi
  simpa only [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using
    LinearIndependent.fintype_card_le_finrank hli

/-- A uniform bound on the actions per complement bounds the normal prime-order family. -/
theorem normal_prime_classes_le_of_actions_le (p m B : ℕ) [Fact p.Prime]
    (hcop : p.Coprime m)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = m →
      Nat.card (P →* MulAut (CyclicPrime p)) ≤ B) :
    gWith (HasNormalPrime p) (p * m) ≤ B * g m := by
  classical
  let A := cls '' {P : FiniteGrp.{0} | Nat.card P = m}
  let : Finite A := (classes_finite m).to_subtype
  let : Fintype A := Fintype.ofFinite A
  have hrep (c : A) : ∃ P : FiniteGrp.{0}, Nat.card P = m ∧ cls P = c := by
    obtain ⟨P, hP, hPc⟩ := c.property
    exact ⟨P, hP, hPc⟩
  choose P hP hPc using hrep
  let : Finite (MulAut (CyclicPrime p)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime p) => (e : CyclicPrime p → CyclicPrime p)) DFunLike.coe_injective
  let (c : A) : Finite (P c →* MulAut (CyclicPrime p)) := Finite.of_injective
    (fun φ : P c →* MulAut (CyclicPrime p) => (φ : P c → MulAut (CyclicPrime p))) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut (CyclicPrime p)) : Finite (CyclicPrime p ⋊[φ] D) :=
    Finite.of_equiv (CyclicPrime p × D) SemidirectProduct.equivProd.symm
  let S := Σ c : A, P c →* MulAut (CyclicPrime p)
  let code (t : S) := cls (FiniteGrp.of (CyclicPrime p ⋊[t.2] (P t.1)))
  have hcover : classesWith (HasNormalPrime p) (p * m) ⊆ Set.range code := by
    rintro c ⟨G, ⟨hG, N, hNor, hN⟩, hcls⟩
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
    let d : A := ⟨cls H, ⟨H, hH, rfl⟩⟩
    obtain ⟨eK⟩ := (cls_eq_iff H (P d)).1 (hPc d).symm
    let eN : N ≃* CyclicPrime p := mulEquivOfPrimeCardEq hN (card_cyclicPrime p)
    have hnormalizes : K ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    let ψ := (MulAut.congr eN).toMonoidHom.comp (φ.comp eK.symm.toMonoidHom)
    let e := (SemidirectProduct.mulEquivSubgroup hK).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN eK)
    refine ⟨⟨d, ψ⟩, ?_⟩
    exact ((cls_eq_iff (FiniteGrp.of (CyclicPrime p ⋊[ψ] (P d))) G).2 ⟨e.symm⟩).trans hcls
  change (classesWith (HasNormalPrime p) (p * m)).ncard ≤ _
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card S := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := code))
    _ = ∑ c : A, Nat.card (P c →* MulAut (CyclicPrime p)) := Nat.card_sigma
    _ ≤ ∑ _ : A, B := Finset.sum_le_sum fun c _ => hB (P c) (hP c)
    _ = B * g m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
      rfl

/-- The number of classes with a normal subgroup of prime order `p`
and index coprime to `p` is at most `m` for each complement class. -/
theorem normal_prime_classes_le (p m : ℕ) [Fact p.Prime] (hcop : p.Coprime m) :
    gWith (HasNormalPrime p) (p * m) ≤ m * g m :=
  normal_prime_classes_le_of_actions_le p m m hcop fun P hP =>
    (card_actions_on_prime_le p P).trans_eq hP

/-- The normal Sylow-three family at orders `3 * 2 ^ a`. -/
abbrev HasNormalThree : FiniteGrp.{0} → Prop := HasNormalPrime 3

/-- At order `3 * 2 ^ a`, at most `2 ^ a` classes with a normal Sylow-three
subgroup have any given complement class. -/
theorem normal_three_classes_le (a : ℕ) :
    gWith HasNormalThree (3 * 2 ^ a) ≤ 2 ^ a * g (2 ^ a) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact normal_prime_classes_le 3 (2 ^ a) (Nat.Coprime.pow_right a (by decide))

/-- Reindex a nonnegative sum over a fixed prime odd part below a power of two. -/
theorem sum_lt_pow_oddPart_eq_prime_le {p : ℕ} (hp : p.Prime) (m : ℕ) (f : ℕ → ℕ) :
    (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, f n) ≤
      ∑ a ∈ range (m - Nat.log 2 p), f (p * 2 ^ a) := by
  have hsub : {n ∈ Ico 1 (2 ^ m) | oddPart n = p} ⊆
      (range (m - Nat.log 2 p)).image (fun a => p * 2 ^ a) := by
    intro n hn
    obtain ⟨hrange, hodd⟩ := mem_filter.mp hn
    have hlt := (mem_Ico.mp hrange).2
    let a := n.factorization 2
    have heq : 2 ^ a * p = n := hodd ▸ Nat.ordProj_mul_ordCompl_eq_self n 2
    have hbound : 2 ^ (a + Nat.log 2 p) < 2 ^ m := by
      rw [pow_add]
      calc
        _ ≤ 2 ^ a * p := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne_zero)
        _ < 2 ^ m := heq ▸ hlt
    have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hbound
    exact mem_image.mpr ⟨a, mem_range.mpr (by omega), (Nat.mul_comm _ _).trans heq⟩
  calc
    _ ≤ ∑ n ∈ (range (m - Nat.log 2 p)).image (fun a => p * 2 ^ a), f n :=
      sum_le_sum_of_subset hsub
    _ = ∑ a ∈ range (m - Nat.log 2 p), f (p * 2 ^ a) :=
      sum_image fun _ _ _ _ h =>
        Nat.pow_right_injective (by decide : 1 < 2) (Nat.mul_left_cancel hp.pos h)

/-- Every normal prime-order contribution below `2 ^ m` is bounded
by the weighted sum of its possible complement counts. -/
theorem sum_normal_prime_classes_le (p m : ℕ) [Fact p.Prime] (hpodd : p ≠ 2) :
    (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, gWith (HasNormalPrime p) n) ≤
      ∑ a ∈ range (m - Nat.log 2 p), 2 ^ a * g (2 ^ a) := by
  have hp : Nat.Prime p := Fact.out
  have hcop : Nat.Coprime p 2 := (Nat.coprime_two_left.2 (hp.odd_of_ne_two hpodd)).symm
  exact (sum_lt_pow_oddPart_eq_prime_le hp m (gWith (HasNormalPrime p))).trans
    (sum_le_sum fun a _ => normal_prime_classes_le p (2 ^ a) (hcop.pow_right a))

/-- info: 'Erdos1160.normal_prime_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_prime_classes_le

/-- info: 'Erdos1160.normal_three_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_three_classes_le

/-- info: 'Erdos1160.sum_normal_prime_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_normal_prime_classes_le

end Erdos1160
