module

public import Erdos1160.Classes
import Erdos1160.OrderOneHundredFiftySplit
import all Erdos1160.OrderSeventyFive
import Erdos1160.QuinaryPlaneAutomorphisms
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Counting groups of order one hundred fifty

Both order-six complements are counted by their actions on the cyclic
or elementary abelian kernel of order twenty-five. Two involutions
generate the symmetric complement.
-/

@[expose] public section

namespace Erdos1160

private abbrev CyclicSix := Multiplicative (ZMod 6)
private abbrev SymmetricSix := Equiv.Perm (Fin 3)
private abbrev CyclicTwentyFive := Multiplicative (ZMod 25)
private abbrev ElementaryTwentyFive := Multiplicative (ZMod 5 × ZMod 5)

private theorem card_mulAut_cyclic_twenty_five : Nat.card (MulAut CyclicTwentyFive) = 20 := by
  rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

/-- At most 1,924 groups have order one hundred fifty up to isomorphism. -/
theorem g_one_hundred_fifty_le : g 150 ≤ 1924 := by
  classical
  let (H : Type) [Group H] [Finite H] : Finite (MulAut H) := Finite.of_injective
    (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective
  let (N H : Type) [Group N] [Finite N] [Group H] [Finite H] :
      Finite (H →* MulAut N) := Finite.of_injective
    (fun f : H →* MulAut N => (f : H → MulAut N)) DFunLike.coe_injective
  let (N H : Type) [Group N] [Finite N] [Group H] [Finite H] (φ : H →* MulAut N) :
      Finite (N ⋊[φ] H) := Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm
  let I := (CyclicSix →* MulAut CyclicTwentyFive) ⊕
    ((SymmetricSix →* MulAut CyclicTwentyFive) ⊕
      ((CyclicSix →* MulAut ElementaryTwentyFive) ⊕ (SymmetricSix →* MulAut ElementaryTwentyFive)))
  let model : I → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of (CyclicTwentyFive ⋊[φ] CyclicSix)
    | Sum.inr (Sum.inl φ) => FiniteGrp.of (CyclicTwentyFive ⋊[φ] SymmetricSix)
    | Sum.inr (Sum.inr (Sum.inl φ)) => FiniteGrp.of (ElementaryTwentyFive ⋊[φ] CyclicSix)
    | Sum.inr (Sum.inr (Sum.inr φ)) => FiniteGrp.of (ElementaryTwentyFive ⋊[φ] SymmetricSix)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 150} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_one_hundred_fifty_models G hG with ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩
    · exact ⟨Sum.inl φ, ((cls_eq_iff G _).mpr h).symm⟩
    · exact ⟨Sum.inr (Sum.inl φ), ((cls_eq_iff G _).mpr h).symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl φ)), ((cls_eq_iff G _).mpr h).symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr φ)), ((cls_eq_iff G _).mpr h).symm⟩
  have h₁ : Nat.card (CyclicSix →* MulAut CyclicTwentyFive) ≤ 20 :=
    card_cyclic_action_le_mulAut.trans_eq card_mulAut_cyclic_twenty_five
  have hInv : Nat.card {x : MulAut CyclicTwentyFive // x ^ 2 = 1} ≤ 20 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      card_mulAut_cyclic_twenty_five
  have h₂ : Nat.card (SymmetricSix →* MulAut CyclicTwentyFive) ≤ 400 :=
    (card_symmetric_six_actions_le.trans (Nat.pow_le_pow_left hInv 2))
  have h₃ : Nat.card (CyclicSix →* MulAut ElementaryTwentyFive) ≤ 480 :=
    card_cyclic_action_le_mulAut.trans_eq card_mulAut_elementary_twenty_five
  have h₄ : Nat.card (SymmetricSix →* MulAut ElementaryTwentyFive) ≤ 1024 :=
    card_symmetric_six_actions_le.trans
      (Nat.pow_le_pow_left card_involutive_mulAut_elementary_twenty_five_le 2)
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 150}).ncard ≤ 1924
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 1924 := by
      simp only [I, Nat.card_sum]
      omega

/-- info: 'Erdos1160.g_one_hundred_fifty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_one_hundred_fifty_le

end Erdos1160
