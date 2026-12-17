module

public import Erdos1160.OrderFourHundredThirtyTwoNineActions
public import Erdos1160.OrderFourHundredThirtyTwoNormalNine
public import Erdos1160.OrderFourHundredThirtyTwoNormalThree
public import Erdos1160.OrderFourHundredThirtyTwoNormalTwentySeven
public import Erdos1160.OrderFourHundredThirtyTwoSixteen
public import Erdos1160.OrderFourHundredThirtyTwoSylow
import all Erdos1160.OrderTwicePrimeSquare

/-!
# Groups of order four hundred thirty-two

The Sylow three action supplies a normal subgroup of order three, nine,
or twenty-seven. A normal subgroup of order nine gives a split extension
over the elementary abelian group if there is no normal subgroup of order three.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_normal_odd_at_four_hundred_thirty_two (G : FiniteGrp.{0})
    (hG : Nat.card G = 432) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 9 ∨ Nat.card N = 27) := by
  rcases order_four_hundred_thirty_two_sylow_three_cases hG with h | ⟨hcount, _⟩
  · exact h
  · obtain ⟨N, hn, hN⟩ := exists_normal_three_subgroup_of_card_sylow_three_eq_sixteen hG hcount
    exact ⟨N, hn, hN.imp_right Or.inl⟩

private theorem elementary_of_card_nine_and_cube_one {P : Type} [Group P] [Finite P]
    (hP : Nat.card P = 9) (hcube : ∀ x : P, x ^ 3 = 1) :
    Nonempty (P ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
  rcases order_prime_square_models Nat.prime_three (FiniteGrp.of P) hP with h | h
  · obtain ⟨e⟩ := h
    let f : P ≃* Multiplicative (ZMod 9) := e
    let x := Multiplicative.ofAdd (1 : ZMod 9)
    have hx : x ^ 3 = 1 := by
      calc
        _ = (f (f.symm x)) ^ 3 := by rw [f.apply_symm_apply]
        _ = f ((f.symm x) ^ 3) := (map_pow f _ _).symm
        _ = 1 := by rw [hcube, map_one]
    exact ((by decide +kernel : (Multiplicative.ofAdd (1 : ZMod 9)) ^ 3 ≠ 1) hx).elim
  · exact h

/-- There are at most 4737888 isomorphism classes of groups of order 432. -/
theorem g_four_hundred_thirty_two_le : g 432 ≤ 4737888 := by
  let A := classesWith HasNormalThree 432
  let B := classesWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧
    HasSplitPresentation (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))) Q G) 432
  let C := classesWith HasNormalOrderTwentySeven 432
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 432} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases ha : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, ha⟩, rfl⟩)
    obtain ⟨K, hn, hK | hK | hK⟩ := exists_normal_odd_at_four_hundred_thirty_two G hG
    · exact (ha ⟨K, hn, hK⟩).elim
    · let : K.Normal := hn
      obtain ⟨hcube, Q, hQ, φ, ⟨e⟩⟩ := order_four_hundred_thirty_two_split_of_normal_nine
        hG K hK ha
      obtain ⟨u⟩ := elementary_of_card_nine_and_cube_one hK hcube
      let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
      exact Or.inl (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQ, _, ⟨v⟩⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, K, hn, hK⟩, rfl⟩
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 4737888 := Nat.add_le_add
      (Nat.add_le_add normal_three_four_hundred_thirty_two_classes_le
        order_four_hundred_thirty_two_plane_splits_le)
      g_four_hundred_thirty_two_normal_sylow_three_le

end Erdos1160

/--
info: 'Erdos1160.g_four_hundred_thirty_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_thirty_two_le
