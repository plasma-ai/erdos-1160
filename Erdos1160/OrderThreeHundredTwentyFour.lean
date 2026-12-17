module

public import Erdos1160.OrderThreeHundredTwentyFourActions
public import Erdos1160.OrderThreeHundredTwentyFourKlein
public import Erdos1160.OrderThreeHundredTwentyFourSylow

import Erdos1160.KleinOddActionBound
import Erdos1160.OrderEightyOne
import Erdos1160.SylowCore

/-!
# Groups of order 324

The Sylow three subgroup is normal, or the alternating quotient gives
a normal Klein four subgroup or an elementary abelian kernel with an
alternating complement. Sum the three corresponding action bounds.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem gWith_order_three_hundred_twenty_four_normal_klein_le :
    gWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 81 ∧
      HasSplitPresentation (FiniteGrp.of Klein) P G) 324 ≤ 37422 := by
  let N := FiniteGrp.of Klein
  refine (gWith_by_kernel_le
    (P := fun P G => HasSplitPresentation N P G) 81 324 81 ?_ ?_).trans
      (Nat.mul_le_mul_right _ g_eighty_one_le)
  · rintro P P' G e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
  · intro P hP
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (P →* MulAut N) := Finite.of_injective
      (fun φ : P →* MulAut N => (φ : P → MulAut N)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives N P 324 81
    have hOdd : Odd (Nat.card P) := by rw [hP]; decide
    exact ⟨P →* MulAut N, inferInstance, id,
      (card_klein_four_actions_of_odd_card_le hOdd).trans_eq hP,
      fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

/-- There are at most 4153326 isomorphism classes of groups of order 324. -/
theorem g_three_hundred_twenty_four_le : g 324 ≤ 4153326 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 324
  let B := classesWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 81 ∧
    HasSplitPresentation (FiniteGrp.of Klein) P G) 324
  let C := classesWith (HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
    (FiniteGrp.of (alternatingGroup (Fin 4)))) 324
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 324} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    let P : Sylow 3 G := default
    have hP : Nat.card P = 81 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 4) hG (by decide)).1
    by_cases hPn : (P : Subgroup G).Normal
    · exact Or.inl (Or.inl ⟨G, ⟨hG, P, hPn, hP⟩, rfl⟩)
    obtain ⟨f, hf, hK⟩ := order_three_hundred_twenty_four_of_nonnormal_three hG P hPn
    rcases order_three_hundred_twenty_four_klein_or_elementary_split hG f hf hK with h | h
    · obtain ⟨N, hNn, hN, ⟨eN⟩⟩ := h
      let : N.Normal := hNn
      have hcomp : N.IsComplement' (P : Subgroup G) :=
        Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
      let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eN (MulEquiv.refl P))
      exact Or.inl (Or.inr ⟨G, ⟨hG, FiniteGrp.of P, hP, _, ⟨e⟩⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 4153326 := Nat.add_le_add
      (Nat.add_le_add gWith_order_three_hundred_twenty_four_normal_three_le
        gWith_order_three_hundred_twenty_four_normal_klein_le)
      gWith_order_three_hundred_twenty_four_elementary_split_le

/-- info: 'Erdos1160.g_three_hundred_twenty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_twenty_four_le

end Erdos1160
