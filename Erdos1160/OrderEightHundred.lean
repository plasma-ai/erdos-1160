module

public import Erdos1160.Definitions

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NormalAbelianHallCount
import all Erdos1160.Order144NormalNine
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredSixty
import Erdos1160.Order1600SylowCore
import all Erdos1160.OrderTwoHundredEightyEightNormalNine
import Erdos1160.PrimeSquareAutRankReduction
import Erdos1160.QuinarySylowTwoWreath
import Erdos1160.SplitActionCount
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Groups of order eight hundred

A normal subgroup of order five gives a prime-kernel extension of a
group of order 160. A normal subgroup of order twenty-five is a Hall
subgroup. For complements of rank five, each generator maps to an
element whose square is the identity.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private theorem normal_five_order_eight_hundred_le :
    gWith (HasNormalPrime 5) 800 ≤ 875200 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := normal_prime_le_of_fixed_quotient_bound 5 160 160 fun Q hQ => by
    let P : Sylow 5 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 32) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 32 :=
      (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 5 32 1 32 Q hQ (by decide) hA
    have hbound : 32 * 5 ^ ((1 : ℕ) + 1).choose 2 = 160 := by decide
    simpa only [hQ, hbound] using he
  exact h.trans (Nat.mul_le_mul_left 160 g_one_hundred_sixty_le)

private theorem order_eight_hundred_two_actions_le (N Q : FiniteGrp.{0}) {d : ℕ}
    (hN : Nat.card N = 25) (hQ : Nat.card Q = 32) (hd : Group.rank Q ≤ d) :
    gWith (HasSplitPresentation N Q) 800 ≤ 32 ^ d := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  exact gWith_split_le_of_sylow_aut N Q 800 32 d (IsPGroup.of_card (n := 5) hQ)
    hd S (card_sylow_two_mulAut_twenty_five_le hN S) (by decide)

private theorem card_sylow_two_mulAut_twenty_five_sq_eq_one_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 25) [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut N)) : Nat.card {x : S // x ^ 2 = 1} ≤ 8 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases mulEquiv_prime_square_models Nat.prime_five hN with hc | he
  · obtain ⟨e⟩ := hc
    let : IsCyclic N := e.isCyclic.mpr inferInstance
    have hS := card_sylow_two_mulAut_cyclic_prime_square_dvd (p := 5) (by decide) hN S
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      ((Nat.le_of_dvd (by decide : 0 < 5 - 1) hS).trans (by decide))
  · obtain ⟨e⟩ := he
    let c := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv.toMultiplicative
    let a := (MulAut.congr (e.trans c)).trans (primeCoordinateMulAutEquivGL 5 2)
    let T : Sylow 2 (GL (Fin 2) (ZMod 5)) := S.mapSurjective (f := a.toMonoidHom) a.surjective
    let s : S ≃* T := S.toSubgroup.equivMapOfInjective a.toMonoidHom a.injective
    exact (card_square_eq_one_congr s).le.trans (card_sylow_two_quinary_plane_sq_eq_one_le T)

private theorem order_eight_hundred_high_rank_actions_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 25) (hQ : Nat.card Q = 32) :
    gWith (HasSplitPresentation N Q) 800 ≤ 32 ^ 4 := by
  by_cases hd : Group.rank Q ≤ 4
  · exact order_eight_hundred_two_actions_le N Q hN hQ hd
  have hr : Group.rank Q = 5 := by
    have h := rank_le_of_card_two_pow (a := 5) Q hQ
    omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  let : Finite (Q →* S) := Finite.of_injective
    (fun e : Q →* S => (e : Q → S)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives
  refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, ?_,
    exists_sylow_action_representatives (IsPGroup.of_card (n := 5) hQ) S⟩
  calc
    _ ≤ Nat.card {s : S // s ^ 2 = 1} ^ Group.rank Q :=
      card_square_one_action_hom_le (order_thirty_two_rank_five_sq_eq_one Q hQ hr)
    _ ≤ 8 ^ Group.rank Q := Nat.pow_le_pow_left (card_sylow_two_mulAut_twenty_five_sq_eq_one_le N hN S) _
    _ ≤ 32 ^ 4 := by rw [hr]; decide

private def splitTwentyFive (R : FiniteGrp.{0} → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧ R Q ∧ HasSplitPresentation N Q G

private theorem split_twenty_five_le (R : FiniteGrp.{0} → Prop) {B : ℕ}
    (hB : ∀ N Q : FiniteGrp.{0}, Nat.card N = 25 → Nat.card Q = 32 → R Q →
      gWith (HasSplitPresentation N Q) 800 ≤ B) :
    gWith (splitTwentyFive R) 800 ≤ 2 * (gWith R 32 * B) := by
  have h := gWith_semidirect_classes_le (fun _ => True) R 25 32 B
    (fun N Q hN _ hQ hR => hB N Q hN hQ hR)
  have h25 : gWith (fun _ => True) 25 = 2 := by
    have hg : g 25 = 2 := g_prime_sq Nat.prime_five
    simpa [gWith, g] using hg
  rw [show (800 : ℕ) = 25 * 32 by decide]
  unfold splitTwentyFive HasSplitPresentation
  simpa only [true_and, h25] using h

private theorem normal_twenty_five_order_eight_hundred_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 800 ≤
      20905984 := by
  let A := classesWith (splitTwentyFive fun Q => Group.rank Q ≤ 3) 800
  let B := classesWith (splitTwentyFive fun Q => 4 ≤ Group.rank Q) 800
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 800 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    have hidx : N.index = 32 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 32 := hQ.symm.index_eq_card.symm.trans hidx
    have hs : HasSplitPresentation (FiniteGrp.of N) (FiniteGrp.of Q) G :=
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩
    by_cases hr : Group.rank Q ≤ 3
    · exact Or.inl ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQcard, hr, hs⟩, rfl⟩
    · have hr' : 4 ≤ Group.rank Q := by omega
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQcard, hr', hs⟩, rfl⟩
  have hlow : gWith (fun Q : FiniteGrp.{0} => Group.rank Q ≤ 3) 32 ≤ 95 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 32)).trans
      g_thirty_two_le_ninety_five
  have hA : A.ncard ≤ 2 * (95 * 32 ^ 3) :=
    (split_twenty_five_le _ (fun N Q hN hQ hr =>
      order_eight_hundred_two_actions_le N Q hN hQ hr)).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hlow))
  have hB : B.ncard ≤ 2 * (7 * 32 ^ 4) :=
    (split_twenty_five_le _ (fun N Q hN hQ _ => order_eight_hundred_high_rank_actions_le N Q hN hQ)).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_thirty_two_rank_ge_four_le_seven))
  have hfin : (A ∪ B).Finite := (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hcover hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

/-- There are at most 21,781,184 groups of order 800 up to isomorphism. -/
theorem g_eight_hundred_le_21781184 : g 800 ≤ 21781184 := by
  let A := classesWith (HasNormalPrime 5) 800
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 800
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 800} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hn, h | h⟩ :=
      normal_five_or_twenty_five_of_card_two_pow_mul_twenty_five (n := 5) (by decide) hG
    · exact Or.inl ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
  have hfin : (A ∪ B).Finite := (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hcover hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add normal_five_order_eight_hundred_le
      normal_twenty_five_order_eight_hundred_le))

theorem g_eight_hundred_le : g 800 ≤ 476863168 :=
  g_eight_hundred_le_21781184.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_eight_hundred_le_21781184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eight_hundred_le_21781184

/-- info: 'Erdos1160.g_eight_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eight_hundred_le
