module

public import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.SylowCore

/-!
# Split groups of order 216 with kernel of order three

The actions of a complement of order seventy-two on a cyclic group of order
three factor through a quotient of order at most eight. Representatives for
complement classes and their actions cover the split family.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private theorem cardinal_actions_order_seventy_two_on_three (H : FiniteGrp.{0})
    (hH : Nat.card H = 72) : Nat.card (H →* MulAut (CyclicPrime 3)) ≤ 8 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A : Sylow 3 H := Classical.choice inferInstance
  have hA : Nat.card A = 9 ∧ A.index = 8 :=
    sylow_card_index_of_card_eq_prime_pow_mul A (a := 2) (k := 8)
      (by simpa only [Nat.reducePow, Nat.reduceMul] using hH) (by decide)
  have hcop : (Nat.card A).Coprime (3 - 1) := by rw [hA.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 3 (A : Subgroup H) hcop).trans_eq hA.2

/-- At most 64 models cover semidirect products with a kernel of order three
and a complement of order seventy-two whose Sylow three subgroup is nonnormal. -/
theorem exists_order_three_nonnormal_complement_seventy_two_models :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}), Nat.card M ≤ 64 ∧
      ∀ (N H : Type) [Group N] [Finite N] [Group H] [Finite H],
        Nat.card N = 3 → Nat.card H = 72 →
        (¬ ∃ A : Subgroup H, A.Normal ∧ Nat.card A = 9) → ∀ φ : H →* MulAut N,
          ∃ i, Nonempty ((N ⋊[φ] H) ≃* model i) := by
  classical
  let P₀ (H : FiniteGrp.{0}) := ¬ ∃ A : Subgroup H, A.Normal ∧ Nat.card A = 9
  let X := classesWith P₀ 72
  let : Fintype X := (classesWith_finite P₀ 72).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hP (x : X) : Nat.card (P x) = 72 := x.property.choose_spec.1.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let Actions (x : X) := P x →* MulAut (CyclicPrime 3)
  let (x : X) : Finite (Actions x) := Finite.of_injective
    (fun φ : Actions x => (φ : P x → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  let (x : X) (φ : Actions x) : Finite (CyclicPrime 3 ⋊[φ] P x) :=
    Finite.of_equiv (CyclicPrime 3 × P x) SemidirectProduct.equivProd.symm
  let model (s : Sigma Actions) := FiniteGrp.of (CyclicPrime 3 ⋊[s.2] P s.1)
  let e := Finite.equivFin (Sigma Actions)
  refine ⟨_, inferInstance, model ∘ e.symm, ?_, ?_⟩
  · have hcard : Fintype.card X = gWith P₀ 72 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rfl
    calc
      _ = Nat.card (Sigma Actions) := Nat.card_congr e.symm
      _ = ∑ x : X, Nat.card (Actions x) := Nat.card_sigma
      _ ≤ ∑ _ : X, 8 := Finset.sum_le_sum fun x _ =>
        cardinal_actions_order_seventy_two_on_three (P x) (hP x)
      _ = 8 * gWith P₀ 72 := by simp [hcard, mul_comm]
      _ ≤ 64 := Nat.mul_le_mul_left 8 g_seventy_two_nonnormal_three_le_eight
  · intro N H _ _ _ _ hN hH hn φ
    let H' := FiniteGrp.of H
    let x : X := ⟨cls H', H', ⟨hH, hn⟩, rfl⟩
    obtain ⟨eH⟩ := (cls_eq_iff H' (P x)).mp (hcls x).symm
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hThree : Nat.card (CyclicPrime 3) = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let eN := mulEquivOfPrimeCardEq hN hThree
    let ψ := (MulAut.congr eN).toMonoidHom.comp (φ.comp eH.symm.toMonoidHom)
    refine ⟨e ⟨x, ψ⟩, ?_⟩
    change Nonempty ((N ⋊[φ] H) ≃* model (e.symm (e ⟨x, ψ⟩)))
    rw [Equiv.symm_apply_apply]
    exact ⟨SemidirectProduct.congr' eN eH⟩

/-- info: 'Erdos1160.exists_order_three_nonnormal_complement_seventy_two_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_order_three_nonnormal_complement_seventy_two_models

end Erdos1160
