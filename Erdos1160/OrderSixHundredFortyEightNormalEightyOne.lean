module

public import Erdos1160.NormalPrime

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderEight
import Erdos1160.OrderEightSingleActionBound
import Erdos1160.OrderEightyOne
import Erdos1160.OrderEightyOneAutomorphismOrder
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.TernarySylowTwoWreath
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Order 648 with a normal Sylow three subgroup

The complement has order eight. The elementary abelian kernel is counted
separately using the square-one elements of its Sylow automorphism subgroup.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private abbrev ElementaryKernel := FiniteGrp.of ElementaryTernaryEightyOne

private theorem elementaryKernel_card : Nat.card ElementaryKernel = 81 := by
  change Nat.card (Fin 4 → ZMod 3) = 81
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem split_elementary_eighty_one_eight_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 8) :
    gWith (HasSplitPresentation ElementaryKernel Q) 648 ≤ 262144 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut ElementaryKernel) := Finite.of_injective
    (fun e : MulAut ElementaryKernel => (e : ElementaryKernel → ElementaryKernel))
    DFunLike.coe_injective
  let S : Sylow 2 (MulAut ElementaryKernel) := default
  let : Finite (Q →* S) := Finite.of_injective (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
  let a := primeCoordinateMulAutEquivGL 3 4
  let T : Sylow 2 (GL (Fin 4) (ZMod 3)) := S.mapSurjective (f := a.toMonoidHom) a.surjective
  let e : S ≃* T := S.toSubgroup.equivMapOfInjective a.toMonoidHom a.injective
  obtain ⟨U, _, hU⟩ := exists_sylow_two_ternary_four
  have hs : Nat.card {x : S // x ^ 2 = 1} ≤ 52 :=
    ((card_square_eq_one_congr (e.trans (T.equiv U))).trans hU).le
  have hb := (order_eighty_one_aut_sylow_two_le elementaryKernel_card S).1
  apply gWith_split_le_of_representatives
  exact ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp,
    (card_hom_from_order_eight_le_of_sq_eq_one hQ hb hs).trans (by decide),
    exists_sylow_action_representatives (IsPGroup.of_card (n := 3) hQ) S⟩

private theorem split_nonelementary_eighty_one_eight_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 81) (hQ : Nat.card Q = 8)
    (hn : ¬ Nonempty (N ≃* ElementaryKernel)) :
    gWith (HasSplitPresentation N Q) 648 ≤ 32768 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := (order_eighty_one_aut_sylow_two_le hN S).2 hn
  exact gWith_split_le_of_sylow_aut N Q 648 32 3 (IsPGroup.of_card (n := 3) hQ)
    (rank_le_of_card_two_pow Q hQ) S hS (by decide)

private def HasSplitOrderEightComplement (N G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 8 ∧ HasSplitPresentation N Q G

private theorem split_order_eight_complement_le (N : FiniteGrp.{0}) (B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 8 → gWith (HasSplitPresentation N Q) 648 ≤ B) :
    gWith (HasSplitOrderEightComplement N) 648 ≤ 5 * B := by
  apply (gWith_by_kernel_le (HasSplitPresentation N) 8 648 B ?_ hB).trans
    (Nat.mul_le_mul_right B g_eight_le_five)
  rintro Q Q' E e ⟨φ, ⟨u⟩⟩
  exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl N) e.symm)⟩⟩

/-- At most 77,004,800 classes of order 648 have a normal subgroup of order 81. -/
theorem normal_eighty_one_order_six_hundred_forty_eight_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 648 ≤
      77004800 := by
  let R (N G : FiniteGrp.{0}) := ¬ Nonempty (N ≃* ElementaryKernel) ∧ HasSplitOrderEightComplement N G
  let A := classesWith (HasSplitOrderEightComplement ElementaryKernel) 648
  let B := classesWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧ R N G) 648
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 648 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    have hidx : N.index = 8 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 8 := hQ.symm.index_eq_card.symm.trans hidx
    let u := (SemidirectProduct.mulEquivSubgroup hQ).symm
    by_cases hE : Nonempty (N ≃* ElementaryKernel)
    · obtain ⟨e⟩ := hE
      let v := u.trans (SemidirectProduct.congr' e (MulEquiv.refl Q))
      exact Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, FiniteGrp.of N, hN,
        hE, FiniteGrp.of Q, hQcard, _, ⟨u⟩⟩, rfl⟩
  have hA : A.ncard ≤ 1310720 :=
    split_order_eight_complement_le ElementaryKernel 262144 split_elementary_eighty_one_eight_le
  have hB : B.ncard ≤ 75694080 := by
    have ht : ∀ N N' E : FiniteGrp.{0}, (N' ≃* N) → R N E → R N' E := by
      rintro N N' E e ⟨hn, Q, hQ, φ, ⟨u⟩⟩
      refine ⟨fun h => hn ⟨e.symm.trans h.some⟩,
        Q, hQ, _, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) e.symm (MulEquiv.refl Q))⟩⟩
    have hcnt (N : FiniteGrp.{0}) (hN : Nat.card N = 81) :
        gWith (R N) 648 ≤ 163840 := by
      by_cases hn : ¬ Nonempty (N ≃* ElementaryKernel)
      · have hR : R N = HasSplitOrderEightComplement N := by
          funext G
          exact propext ⟨And.right, fun h => ⟨hn, h⟩⟩
        rw [hR]
        exact split_order_eight_complement_le N 32768
          (fun Q hQ => split_nonelementary_eighty_one_eight_le N Q hN hQ hn)
      · have hR : R N = fun _ => False := by
          funext G
          exact propext ⟨fun h => hn h.1, False.elim⟩
        rw [hR]
        simp [gWith]
    exact (gWith_by_kernel_le R 81 648 163840 ht hcnt).trans
      (Nat.mul_le_mul_right 163840 g_eighty_one_le)
  have hfin : (A ∪ B).Finite := (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hcover hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

end Erdos1160

/--
info: 'Erdos1160.normal_eighty_one_order_six_hundred_forty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_eighty_one_order_six_hundred_forty_eight_le
