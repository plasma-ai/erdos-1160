module

public import Erdos1160.OrderTwoHundredSixtyFourSylow

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderTwentyFour

/-!
# Groups of order 264

A normal Sylow eleven subgroup contributes at most twenty-four
complement actions per complement class. A transfer complement of
order 24 contributes at most 121 actions of the cyclic group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_sylow_eleven_mulAut_order_twenty_four_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 24) [Fact (Nat.Prime 11)] (S : Sylow 11 (MulAut N)) :
    Nat.card S ≤ 121 := by
  classical
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hi : Function.Injective (MulAut.toPerm N) := by
    intro f g h
    exact MulEquiv.ext fun x => Equiv.congr_fun h x
  have hd := Subgroup.card_dvd_of_injective (MulAut.toPerm N) hi
  rw [Nat.card_perm, hN] at hd
  obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
  have ht := S.toSubgroup.card_subgroup_dvd_card.trans hd
  rw [show Nat.card S.toSubgroup = 11 ^ k from hk] at ht
  have hl : k ≤ 2 := by
    by_contra! hn
    exact (by decide : ¬ 11 ^ 3 ∣ (24 : ℕ).factorial)
      ((pow_dvd_pow 11 (show 3 ≤ k by omega)).trans ht)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide : 0 < 11) hl

/-- There are at most 4785 isomorphism classes of groups of order 264. -/
theorem g_two_hundred_sixty_four_le : g 264 ≤ 4785 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let C := FiniteGrp.of (CyclicPrime 11)
  let A := classesWith (HasNormalPrime 11) 264
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 24 ∧
    HasSplitPresentation N C E) 264
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 264} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_two_hundred_sixty_four_sylow_cases G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 792 := (normal_prime_classes_le 11 24 (by decide)).trans
    (Nat.mul_le_mul_left 24 g_twenty_four_le_thirty_three)
  have hB : B.ncard ≤ 3993 := by
    have hh := gWith_split_le_of_fixed_complement_bound C 24 264 121 ?_
    · exact hh.trans (Nat.mul_le_mul_right 121 g_twenty_four_le_thirty_three)
    intro N hN
    let S : Sylow 11 (MulAut N) := default
    have hC : Nat.card C = 11 := by change Nat.card (CyclicPrime 11) = 11; simp [CyclicPrime]
    exact gWith_split_le_of_sylow_aut N C 264 121 1 (IsPGroup.of_card (n := 1) hC)
      (cyclic_prime_rank_le_one 11) S (card_sylow_eleven_mulAut_order_twenty_four_le N hN S) (by decide)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 4785 := Nat.add_le_add hA hB

/-- info: 'Erdos1160.g_two_hundred_sixty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_sixty_four_le

end Erdos1160
