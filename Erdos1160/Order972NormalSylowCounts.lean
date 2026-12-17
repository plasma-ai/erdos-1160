module

public import Erdos1160.SplitActionCount

import Erdos1160.FrattiniCoprimeSylow
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.KleinOddActionBound
import all Erdos1160.Order144NormalNine
import Erdos1160.OrderFourAndSix
import all Erdos1160.OrderFourHundredEightySix
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Normal Sylow counts at order 972

With normal Sylow three, use the cyclic and elementary complements of
order four. With normal Klein four, count the actions of the odd
complement on that subgroup.
-/

@[expose] public section

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem card_sylow_two_order243_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 243) [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut N)) : Nat.card S ≤ 1024 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 3) (a := 5) (by decide) hN S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem gWith_order972_normal_three_pair_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 243) (hQ : Nat.card Q = 4) :
    gWith (HasSplitPresentation N Q) 972 ≤ 10816 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hQ₂ : IsPGroup 2 Q := IsPGroup.of_card (n := 2) hQ
  let S : Sylow 2 (MulAut N) := default
  rcases order_four_models Q hQ with h | h
  · obtain ⟨e⟩ := h
    have hr : Group.rank Q ≤ 1 := (Group.rank_congr e).trans_le (cyclic_prime_rank_le_one 4)
    exact (gWith_split_le_of_sylow_aut N Q 972 1024 1 hQ₂ hr S
      (card_sylow_two_order243_le N hN S) (by decide)).trans (by decide)
  · obtain ⟨e⟩ := h
    have hsq (x : Q) : x ^ 2 = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      exact (by decide +kernel : ∀ y : Klein, y ^ 2 = 1) (e x)
    have hr := rank_le_two_of_card_prime_sq Nat.prime_two hQ
    let : Finite (MulAut N) := Finite.of_injective
      (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
    let : Finite (Q →* S) := Finite.of_injective
      (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives N Q 972 10816
    refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, ?_,
      exists_sylow_action_representatives hQ₂ S⟩
    exact (card_square_one_action_hom_le hsq).trans
      ((Nat.pow_le_pow_left (card_involutions_order_two_hundred_forty_three_sylow_two_le hN S) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 104) hr))

/-- Groups of order 972 with normal Sylow three contribute at most
348,167,040 classes. -/
theorem gWith_order972_normal_three_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 243) 972 ≤
      348167040 := by
  let R (G : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 243 ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 4 ∧ True ∧ HasSplitPresentation N Q G
  have hcover : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G,
      N.Normal ∧ Nat.card N = 243) 972 ⊆ classesWith R 972 := by
    rintro _ ⟨G, ⟨hG, N, hNn, hN⟩, rfl⟩
    let : N.Normal := hNn
    have hidx : N.index = 4 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hidx,
      trivial, _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  have hR := gWith_split_le_of_kernel_and_complement_bounds 243 4 972 10816
    (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => gWith_order972_normal_three_pair_le N Q hN hQ)
  rw [g_four] at hR
  exact (Set.ncard_le_ncard hcover (classesWith_finite R 972)).trans
    (hR.trans (Nat.mul_le_mul_right _ g_order243_le))

private theorem gWith_order972_normal_klein_split_le :
    gWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 243 ∧
      HasSplitPresentation (FiniteGrp.of Klein) P G) 972 ≤ 3911085 := by
  let N := FiniteGrp.of Klein
  refine (gWith_by_kernel_le
    (P := fun P G => HasSplitPresentation N P G) 243 972 243 ?_ ?_).trans
      (Nat.mul_le_mul_right _ g_order243_le)
  · rintro P P' G e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
  · intro P hP
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (P →* MulAut N) := Finite.of_injective
      (fun φ : P →* MulAut N => (φ : P → MulAut N)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives N P 972 243
    have hOdd : Odd (Nat.card P) := by rw [hP]; decide
    exact ⟨P →* MulAut N, inferInstance, id,
      (card_klein_four_actions_of_odd_card_le hOdd).trans_eq hP,
      fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

/-- Groups of order 972 with a normal Klein four subgroup contribute at most
3,911,085 classes. -/
theorem gWith_order972_normal_klein_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
      Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2))) 972 ≤ 3911085 := by
  let R (G : FiniteGrp.{0}) := ∃ P : FiniteGrp.{0}, Nat.card P = 243 ∧
    HasSplitPresentation (FiniteGrp.of Klein) P G
  have hcover : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G,
      N.Normal ∧ Nat.card N = 4 ∧ Nonempty (N ≃* Klein)) 972 ⊆ classesWith R 972 := by
    rintro _ ⟨G, ⟨hG, N, hNn, hN, ⟨eN⟩⟩, rfl⟩
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : N.Normal := hNn
    let P : Sylow 3 G := default
    have hP : Nat.card P = 243 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 4) hG (by decide)).1
    have hcomp : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
    let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' eN (MulEquiv.refl P))
    exact ⟨G, ⟨hG, FiniteGrp.of P, hP, _, ⟨e⟩⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite R 972)).trans
    gWith_order972_normal_klein_split_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order972_normal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order972_normal_three_le

/-- info: 'Erdos1160.gWith_order972_normal_klein_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order972_normal_klein_le
