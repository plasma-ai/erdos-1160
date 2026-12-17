module

public import Erdos1160.Classes

import Erdos1160.ConjugateTupleActionCount
import all Erdos1160.Order1152NormalNine
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderOneHundredTwentyEightHighRank
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.SplitActionCount
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.TernarySylowTwoTripleOrbits
import all Erdos1160.OrderTwoHundredEightyEightNormalNine

/-!
# Order 1152 with normal Sylow three

A kernel of order nine is cyclic or elementary abelian. A complement
of full binary rank has exponent two, so its generator images are
square-one automorphisms of the kernel.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

/-- Splitting order-128 complements by generator rank bounds the normal order-nine family. -/
theorem order1152_normal_nine_ranked_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 1152 ≤
      81501571712 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, _, _⟩ := exists_sylow_two_ternary_two_triple_orbits
  let e : GL (Fin 2) (ZMod 3) ≃* MulAut TernaryPlane := ternaryPlaneAutEquiv
  let T : Sylow 2 (MulAut TernaryPlane) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eT : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  have hT : Nat.card T = 16 := (Nat.card_congr eT.toEquiv).symm.trans hS
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 128 ∧
    HasSplitPresentation CyclicNine Q G
  let L (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 128 ∧
    HasSplitPresentation TernaryPlane Q G
  have hC : gWith C 1152 ≤ 73365 * 128 := by
    refine (gWith_by_kernel_le _ 128 1152 128 (split_transport_complement CyclicNine)
      cyclic_nine_order128_splits_le).trans ?_
    exact Nat.mul_le_mul_right 128 g_one_hundred_twenty_eight_le_73365
  have hL : gWith L 1152 ≤ 73365 * 16 ^ 5 + (256 * 16 ^ 6 + 16 ^ 7) := by
    let R (i : Fin 3) (Q : FiniteGrp.{0}) :=
      (![Group.rank Q ≤ 5, Group.rank Q = 6, Group.rank Q = 7] : Fin 3 → Prop) i
    let W (i : Fin 3) (G : FiniteGrp.{0}) :=
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 128 ∧ R i Q ∧ HasSplitPresentation TernaryPlane Q G
    let caps : Fin 3 → ℕ := ![73365, 256, 1]
    have hR (i : Fin 3) : gWith (R i) 128 ≤ caps i := by
      fin_cases i
      · exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans
          g_one_hundred_twenty_eight_le_73365
      · exact g_one_hundred_twenty_eight_rank_six_le
      · exact g_one_hundred_twenty_eight_rank_seven_le_one
    have hW (i : Fin 3) : gWith (W i) 1152 ≤ caps i * 16 ^ (5 + i.val) := by
      refine (gWith_by_restricted_kernel_le (R i) (fun Q G => HasSplitPresentation TernaryPlane Q G)
        128 1152 (16 ^ (5 + i.val)) (split_transport_complement TernaryPlane) ?_).trans
        (Nat.mul_le_mul_right _ (hR i))
      intro Q hQ hr
      refine gWith_split_le_of_sylow_aut TernaryPlane Q 1152 16 (5 + i.val)
        (IsPGroup.of_card (n := 7) hQ) ?_ T hT.le (by decide)
      fin_cases i
      · exact hr
      · exact (show Group.rank Q = 6 from hr).le
      · exact (show Group.rank Q = 7 from hr).le
    calc
      _ ≤ ∑ i, gWith (W i) 1152 := by
        apply Higman.gWith_le_sum_of_order_cover W
        rintro _ _ ⟨Q, hQ, h⟩
        have hr := rank_le_of_card_two_pow Q (a := 7) hQ
        by_cases h5 : Group.rank Q ≤ 5
        · exact ⟨0, Q, hQ, h5, h⟩
        by_cases h6 : Group.rank Q = 6
        · exact ⟨1, Q, hQ, h6, h⟩
        exact ⟨2, Q, hQ, (show Group.rank Q = 7 by omega), h⟩
      _ ≤ ∑ i, caps i * 16 ^ (5 + i.val) := Finset.sum_le_sum fun i _ => hW i
      _ = _ := by decide +kernel
  let P (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 1152 ⊆ classesWith C 1152 ∪ classesWith L 1152 := by
    rintro _ ⟨G, ⟨hG, N, hNormal, hN⟩, rfl⟩
    let : N.Normal := hNormal
    have hindex : N.index = 128 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 128 := hQ.symm.index_eq_card.symm.trans hindex
    let u := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with h | h
    · obtain ⟨v⟩ := h
      let w : N ≃* CyclicNine := v
      let t := u.trans (SemidirectProduct.congr' w (MulEquiv.refl Q))
      exact Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨t⟩⟩, rfl⟩
    · obtain ⟨v⟩ := h
      let w : N ≃* TernaryPlane := v
      let t := u.trans (SemidirectProduct.congr' w (MulEquiv.refl Q))
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨t⟩⟩, rfl⟩
  calc
    _ ≤ (classesWith C 1152 ∪ classesWith L 1152).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith C 1152 + gWith L 1152 := Set.ncard_union_le _ _
    _ ≤ 81501571712 := by omega

end Erdos1160

/-- info: 'Erdos1160.order1152_normal_nine_ranked_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1152_normal_nine_ranked_le
