module

public import Erdos1160.OddPartThreeSplitCount
import all Erdos1160.OrderEight
import all Erdos1160.OrderSeventyTwoNormalTwo
import all Erdos1160.OrderSeventyTwoNormalTwoSharp

/-!
# Order seventy-two with only the Sylow two-subgroup normal

A trivial action makes the group a direct product, so its order-nine
factor is normal. The two remaining kernel types each admit at most one
nontrivial action from each of the two complement types.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private theorem exists_normal_nine_of_trivial_order_seventy_two_action
    {G : FiniteGrp.{0}} {P C : Type} [Group P] [Group C]
    (hG : Nat.card G = 72) (hP : Nat.card P = 8) (e : G ≃* P ⋊[1] C) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9 := by
  let u := e.trans SemidirectProduct.mulEquivProd
  let f : G →* P := (MonoidHom.fst P C).comp u.toMonoidHom
  have hf : Function.Surjective f := Prod.fst_surjective.comp u.surjective
  have hcard := Subgroup.card_ker_mul_card_of_surjective hf
  rw [hP, hG] at hcard
  exact ⟨f.ker, inferInstance, by omega⟩

private abbrev OrderSeventyTwoNontrivialActionIndex :=
  {i : Fin 5 // i = 2 ∨ i = 4} × Bool

private theorem card_orderSeventyTwoNontrivialActionIndex :
    Nat.card OrderSeventyTwoNontrivialActionIndex = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- At most four groups of order seventy-two have a normal Sylow two-subgroup
and a nonnormal Sylow three-subgroup. -/
theorem g_seventy_two_normal_sylow_two_nonnormal_three_le_four :
    gWith (fun G : FiniteGrp.{0} => HasNormalSylowTwo G ∧
      ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 72 ≤ 4 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P := orderEightGroups
  let (i : Fin 5) : Finite (MulAut (P i)) :=
    Finite.of_injective (fun f : MulAut (P i) => (f : P i → P i)) DFunLike.coe_injective
  let S (i : Fin 5) : Sylow 3 (MulAut (P i)) := default
  have hS (i : Fin 5) : Nat.card (S i) ≤ 3 :=
    card_three_automorphism_group_order_eight (A := S i) (S i).isPGroup'
      (card_orderEightGroups i)
  let actions (C : Type) [Group C] [Finite C] (hC : Nat.card C = 9) (i : Fin 5) :=
    order_nine_action_representatives hC (S i) (hS i)
  let action (C : Type) [Group C] [Finite C] (hC : Nat.card C = 9) (i : Fin 5) :=
    (S i).toSubgroup.subtype.comp (actions C hC i).choose
  let (N C : Type) [Group N] [Group C] [Finite N] [Finite C]
      (φ : C →* MulAut N) : Finite (N ⋊[φ] C) :=
    Finite.of_equiv (N × C) SemidirectProduct.equivProd.symm
  let model (j : OrderSeventyTwoNontrivialActionIndex) : FiniteGrp.{0} :=
    bif j.2 then
      FiniteGrp.of (P j.1.val ⋊[action CyclicNine cyclic_nine_card j.1.val] CyclicNine)
    else
      FiniteGrp.of (P j.1.val ⋊[action ElementaryNine elementary_nine_card j.1.val] ElementaryNine)
  let R (G : FiniteGrp.{0}) := HasNormalSylowTwo G ∧
    ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith R 72 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, ⟨P₀, hP₀⟩, hnon⟩, rfl⟩
    let : (P₀ : Subgroup G).Normal := hP₀
    obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P₀
      (a := 3) (k := 9) hG (by decide)
    have hcop : Nat.Coprime (Nat.card P₀) P₀.index := by rw [hcard, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hcardQ : Nat.card Q = 9 := hQ.symm.index_eq_card.symm.trans hidx
    have hPmodel : ∃ i, Nonempty (P₀ ≃* P i) := by
      rcases order_eight_models P₀ hcard with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨i, ⟨u⟩⟩ := hPmodel
    let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
    have hmodel (C : Type) [Group C] [Finite C] (hC : Nat.card C = 9)
        {φ : C →* MulAut (P i)} (f : G ≃* P i ⋊[φ] C) :
        (i = 2 ∨ i = 4) ∧ Nonempty (G ≃* P i ⋊[action C hC i] C) := by
      obtain ⟨ψ, ⟨t⟩⟩ := semidirect_of_action_in_sylow
        (IsPGroup.of_card (n := 2) hC) (S i) f
      obtain ⟨b, hb, ⟨w⟩⟩ := (actions C hC i).choose_spec ψ
      cases b with
      | false =>
        let trivial := SemidirectProduct.congr
          (φ₁ := (S i).toSubgroup.subtype.comp
            (if (false : Bool) then (actions C hC i).choose else 1))
          (φ₂ := (1 : C →* MulAut (P i))) (MulEquiv.refl _) (MulEquiv.refl _) (by
            intro x
            ext y
            simp)
        exact (hnon (exists_normal_nine_of_trivial_order_seventy_two_action
          hG (card_orderEightGroups i) ((t.trans w).trans trivial))).elim
      | true =>
        have hi : i = 2 ∨ i = 4 := by
          by_contra h
          have hd := (S i).toSubgroup.card_subgroup_dvd_card
          rw [hb rfl] at hd
          exact three_not_dvd_card_mulAut_orderEightGroups i h hd
        exact ⟨hi, ⟨t.trans w⟩⟩
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of Q) hcardQ with hc | he
    · obtain ⟨v⟩ := hc
      obtain ⟨hi, ⟨w⟩⟩ := hmodel CyclicNine cyclic_nine_card (e.trans (SemidirectProduct.congr' u v))
      exact ⟨⟨⟨i, hi⟩, true⟩, (cls_eq_iff _ _).2 ⟨w.symm⟩⟩
    · obtain ⟨v⟩ := he
      obtain ⟨hi, ⟨w⟩⟩ := hmodel ElementaryNine elementary_nine_card
        (e.trans (SemidirectProduct.congr' u v))
      exact ⟨⟨⟨i, hi⟩, false⟩, (cls_eq_iff _ _).2 ⟨w.symm⟩⟩
  calc
    gWith R 72 ≤ (Set.range (cls ∘ model)).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card OrderSeventyTwoNontrivialActionIndex :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 4 := card_orderSeventyTwoNontrivialActionIndex

end Erdos1160

/--
info: 'Erdos1160.g_seventy_two_normal_sylow_two_nonnormal_three_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seventy_two_normal_sylow_two_nonnormal_three_le_four
