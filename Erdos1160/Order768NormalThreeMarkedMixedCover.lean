module

public import Erdos1160.MarkedRankFiveMixedAbelianCharts
public import Erdos1160.NormalPrime

/-!
# Marked mixed Frattini complements at order 768
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- Encode the action on the normal subgroup of order three as a binary
character. -/
noncomputable def cyclicThreeMulAutBinaryEquiv :
    MulAut (CyclicPrime 3) ≃* Multiplicative (ZMod 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  have h₂ : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact mulEquivOfPrimeCardEq hAut h₂

/-- The character labels number three and five when one and two lifts
act nontrivially on the mixed Frattini kernel. -/
theorem card_rank_five_marked_mixed_abelian_labels :
    Nat.card ((Fin 1 → ZMod 2) ⊕ Unit) = 3 ∧
    Nat.card ((Fin 2 → ZMod 2) ⊕ Unit) = 5 := by
  constructor <;> rw [Nat.card_sum, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_unique] <;> decide

/-- With a normal subgroup of order three, a rank-five complement with
noncentral mixed abelian Frattini kernel admits the three-label or
five-label marked chart. -/
theorem order768_normal_three_marked_mixed_frattini_cover {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 768) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 3)
    (P : Subgroup G) (hcomp : N.IsComplement' P)
    (hrank : Group.rank P = 5) (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelEight))
    (hn : ¬ frattini P ≤ center P) :
    ∃ ψ : P →* MulAut (CyclicPrime 3), Nonempty (G ≃* CyclicPrime 3 ⋊[ψ] P) ∧
      ((∃ i : Fin 2, RankFiveMarkedMixedAbelianChart (FiniteGrp.of P)
          (cyclicThreeMulAutBinaryEquiv.toMonoidHom.comp ψ) 1
          (rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep i.succ))) ∨
        RankFiveMarkedMixedAbelianChart (FiniteGrp.of P) (cyclicThreeMulAutBinaryEquiv.toMonoidHom.comp ψ)
          2 rankFiveMixedTwoActiveAction) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hidx : N.index = 256 := by
    have h := N.card_mul_index
    rw [hN, hG] at h
    omega
  have hP : Nat.card P = 256 := hcomp.symm.index_eq_card.symm.trans hidx
  have hC : Nat.card (CyclicPrime 3) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let eN := mulEquivOfPrimeCardEq hN hC
  have hnormalizes : P ≤ normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
  let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
  let ψ := (MulAut.congr eN).toMonoidHom.comp φ
  let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
    (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
  exact ⟨ψ, ⟨e⟩, rank_five_marked_mixed_abelian_frattini_cover (FiniteGrp.of P) hP
    hrank hK hn (cyclicThreeMulAutBinaryEquiv.toMonoidHom.comp ψ)⟩

end Erdos1160

/-- info: 'Erdos1160.order768_normal_three_marked_mixed_frattini_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order768_normal_three_marked_mixed_frattini_cover
