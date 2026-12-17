module

public import Erdos1160.OddPartThreeSplitCount
import all Erdos1160.OrderEight
import Erdos1160.OrderEightAutomorphismCount
import Erdos1160.OrderNineHomConjugacy
import all Erdos1160.OrderSeventyTwoNormalTwo
import Mathlib.Tactic.FinCases

/-!
# Order seventy-two with a normal Sylow two-subgroup

For each of the two order-nine complements, the action in a fixed Sylow three
subgroup of the automorphism group has at most two classes. The cyclic,
cyclic-product and dihedral kernels allow only the trivial action.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private theorem order_nine_action_representatives
    {P C : Type} [Group P] [Group C] [Finite C] (hC : Nat.card C = 9)
    (S : Sylow 3 (MulAut P)) [Finite S] (hS : Nat.card S ≤ 3) :
    ∃ ψ : C →* S, ∀ φ : C →* S, ∃ b : Bool, (b = true → Nat.card S = 3) ∧
      Nonempty (P ⋊[S.toSubgroup.subtype.comp φ] C ≃*
        P ⋊[S.toSubgroup.subtype.comp (if b then ψ else 1)] C) := by
  classical
  by_cases hex : ∃ ψ : C →* S, ψ ≠ 1
  · obtain ⟨ψ, hψ⟩ := hex
    have hs3 : Nat.card S = 3 := by
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
      have hk1 : k ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
        (hk ▸ (show Nat.card S ≤ 3 ^ 1 from hS))
      have hk0 : k ≠ 0 := by
        intro hzero
        have hs : Nat.card S ≤ 1 := by rw [hk, hzero, pow_zero]
        let : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp hs
        exact hψ (MonoidHom.ext fun _ => Subsingleton.elim _ _)
      rw [hk, show k = 1 by omega, pow_one]
    refine ⟨ψ, fun φ => ?_⟩
    by_cases hφ : φ = 1
    · subst φ
      exact ⟨false, by simp, ⟨MulEquiv.refl _⟩⟩
    · obtain ⟨e, he⟩ := exists_mulAut_comp_eq_of_card_nine hC hs3 ψ φ hψ hφ
      refine ⟨true, fun _ => hs3, ⟨SemidirectProduct.congr (MulEquiv.refl P) e ?_⟩⟩
      intro q
      ext p
      exact congrArg (fun s : S => (s : MulAut P) p) (DFunLike.congr_fun he q).symm
  · refine ⟨1, fun φ => ?_⟩
    have hφ : φ = 1 := not_not.mp (fun h => hex ⟨φ, h⟩)
    subst φ
    exact ⟨false, by simp, ⟨MulEquiv.refl _⟩⟩

private theorem card_orderEightGroups (i : Fin 5) : Nat.card (orderEightGroups i) = 8 := by
  fin_cases i
  · change Nat.card (Multiplicative (ZMod 8)) = 8
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · change Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 8
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  · change Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  · exact DihedralGroup.nat_card
  · change Nat.card (QuaternionGroup 2) = 8
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

private theorem three_not_dvd_card_mulAut_orderEightGroups (i : Fin 5)
    (h : ¬ (i = 2 ∨ i = 4)) : ¬ 3 ∣ Nat.card (MulAut (orderEightGroups i)) := by
  fin_cases i
  · exact three_not_dvd_card_mulAut_cyclic_eight
  · exact three_not_dvd_card_mulAut_cyclic_four_times_two
  · exact (h (Or.inl rfl)).elim
  · exact three_not_dvd_card_mulAut_dihedral_four
  · exact (h (Or.inr rfl)).elim

private abbrev OrderSeventyTwoActionIndex :=
  {j : Fin 5 × Bool × Bool // j.2.2 = false ∨ j.1 = 2 ∨ j.1 = 4}

private theorem card_orderSeventyTwoActionIndex : Nat.card OrderSeventyTwoActionIndex = 14 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- At most fourteen order-seventy-two groups have a normal Sylow two-subgroup. -/
theorem g_seventy_two_normal_sylow_two_le_fourteen :
    gWith HasNormalSylowTwo 72 ≤ 14 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P := orderEightGroups
  let (i : Fin 5) : Finite (MulAut (P i)) :=
    Finite.of_injective (fun f : MulAut (P i) => (f : P i → P i)) DFunLike.coe_injective
  let S (i : Fin 5) : Sylow 3 (MulAut (P i)) := default
  have hS (i : Fin 5) : Nat.card (S i) ≤ 3 :=
    card_three_automorphism_group_order_eight (A := S i) (S i).isPGroup' (card_orderEightGroups i)
  have hindex (i : Fin 5) (b : Bool) (hb : b = true → Nat.card (S i) = 3) :
      b = false ∨ i = 2 ∨ i = 4 := by
    cases b
    · exact Or.inl rfl
    · right
      by_contra h
      have hd := (S i).toSubgroup.card_subgroup_dvd_card
      rw [hb rfl] at hd
      exact three_not_dvd_card_mulAut_orderEightGroups i h hd
  let cRep (i : Fin 5) := order_nine_action_representatives cyclic_nine_card (S i) (hS i)
  let eRep (i : Fin 5) := order_nine_action_representatives elementary_nine_card (S i) (hS i)
  let (N Q : Type) [Group N] [Group Q] [Finite N] [Finite Q]
      (φ : Q →* MulAut N) : Finite (N ⋊[φ] Q) :=
    Finite.of_equiv (N × Q) SemidirectProduct.equivProd.symm
  let model (j : OrderSeventyTwoActionIndex) : FiniteGrp.{0} :=
    bif j.val.2.1 then
      FiniteGrp.of (P j.val.1 ⋊[(S j.val.1).toSubgroup.subtype.comp
        (if j.val.2.2 then (cRep j.val.1).choose else 1)] CyclicNine)
    else
      FiniteGrp.of (P j.val.1 ⋊[(S j.val.1).toSubgroup.subtype.comp
        (if j.val.2.2 then (eRep j.val.1).choose else 1)] ElementaryNine)
  have hcover : classesWith HasNormalSylowTwo 72 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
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
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of Q) hcardQ with hc | he
    · obtain ⟨v⟩ := hc
      obtain ⟨φ, ⟨t⟩⟩ := semidirect_of_action_in_sylow
        (IsPGroup.of_card (n := 2) cyclic_nine_card) (S i)
        (e.trans (SemidirectProduct.congr' u v))
      obtain ⟨b, hb, ⟨w⟩⟩ := (cRep i).choose_spec φ
      let j : OrderSeventyTwoActionIndex := ⟨(i, true, b), hindex i b hb⟩
      exact ⟨j, (cls_eq_iff _ _).2 ⟨(t.trans w).symm⟩⟩
    · obtain ⟨v⟩ := he
      obtain ⟨φ, ⟨t⟩⟩ := semidirect_of_action_in_sylow
        (IsPGroup.of_card (n := 2) elementary_nine_card) (S i)
        (e.trans (SemidirectProduct.congr' u v))
      obtain ⟨b, hb, ⟨w⟩⟩ := (eRep i).choose_spec φ
      let j : OrderSeventyTwoActionIndex := ⟨(i, false, b), hindex i b hb⟩
      exact ⟨j, (cls_eq_iff _ _).2 ⟨(t.trans w).symm⟩⟩
  calc
    gWith HasNormalSylowTwo 72 ≤ (Set.range (cls ∘ model)).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card OrderSeventyTwoActionIndex :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 14 := card_orderSeventyTwoActionIndex

end Erdos1160

/--
info: 'Erdos1160.g_seventy_two_normal_sylow_two_le_fourteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seventy_two_normal_sylow_two_le_fourteen
