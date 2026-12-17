module

public import Erdos1160.Classes

import Erdos1160.ConjugateTupleActionCount
import Erdos1160.OrderSixtyFourCount
import Erdos1160.SplitActionCount
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.TernarySylowTwoTripleOrbits
import all Erdos1160.OrderTwoHundredEightyEightNormalNine

/-!
# Order 576 with a normal subgroup of order nine

A kernel of order nine is cyclic or elementary abelian. A complement
of full binary rank has exponent two, so its generator images are
square-one automorphisms of the kernel.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private theorem order64_square_one_of_rank_six (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 64) (hrank : Group.rank Q = 6) (x : Q) : x ^ 2 = 1 := by
  have hp : IsPGroup 2 Q := IsPGroup.of_card (n := 6) hQ
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  have hsize : Nat.card Q = Nat.card (Q ⧸ frattini Q) := by
    rw [card_frattini_quotient_two_pow_rank hp, hrank, hQ]
    decide
  let q := QuotientGroup.mk' (frattini Q)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
  let u := (MulEquiv.ofBijective q hbij).trans e
  apply u.injective
  rw [map_pow, map_one, pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  change (u x).toAdd i + (u x).toAdd i = 0
  exact CharTwo.add_self_eq_zero _

private theorem cyclic_nine_order64_splits_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 64) :
    gWith (HasSplitPresentation CyclicNine Q) 576 ≤ 64 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut CyclicNine) := Finite.of_injective
    (fun e : MulAut CyclicNine => (e : CyclicNine → CyclicNine)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut CyclicNine) := default
  have hA : Nat.card (MulAut CyclicNine) = 6 := by
    change Nat.card (MulAut (Multiplicative (ZMod 9))) = 6
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide +kernel
  have hS : Nat.card S ≤ 2 := by
    rw [S.card_eq_multiplicity, hA]
    decide +kernel
  exact gWith_split_le_of_sylow_aut CyclicNine Q 576 2 6 (IsPGroup.of_card (n := 6) hQ)
    (rank_le_of_card_two_pow Q hQ) S hS (by decide)

private theorem plane_nine_order64_splits_le [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut TernaryPlane)) (hS : Nat.card S = 16)
    (hsq : Nat.card {s : S // s ^ 2 = 1} ≤ 6) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 64) :
    gWith (HasSplitPresentation TernaryPlane Q) 576 ≤ 16 ^ 5 := by
  have hP : IsPGroup 2 Q := IsPGroup.of_card (n := 6) hQ
  by_cases hrank : Group.rank Q ≤ 5
  · exact gWith_split_le_of_sylow_aut TernaryPlane Q 576 16 5 hP hrank S hS.le (by decide)
  · have hR : Group.rank Q = 6 := by
      have h := rank_le_of_card_two_pow Q (a := 6) hQ
      omega
    let : Finite (MulAut TernaryPlane) := Finite.of_injective
      (fun e : MulAut TernaryPlane => (e : TernaryPlane → TernaryPlane)) DFunLike.coe_injective
    let : Finite (Q →* S) := Finite.of_injective
      (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
    apply gWith_split_le_of_representatives
    refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, ?_,
      exists_sylow_action_representatives hP S⟩
    calc
      _ ≤ Nat.card {s : S // s ^ 2 = 1} ^ Group.rank Q :=
        card_square_one_action_hom_le (order64_square_one_of_rank_six Q hQ hR)
      _ ≤ 6 ^ Group.rank Q := Nat.pow_le_pow_left hsq _
      _ ≤ 16 ^ 5 := by rw [hR]; decide

/-- At most 1,119,947,520 groups of order 576 have a normal subgroup of order nine. -/
theorem order576_normal_nine_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 576 ≤
      1119947520 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, hsq, _⟩ := exists_sylow_two_ternary_two_triple_orbits
  let e : GL (Fin 2) (ZMod 3) ≃* MulAut TernaryPlane := ternaryPlaneAutEquiv
  let T : Sylow 2 (MulAut TernaryPlane) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eT : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  have hT : Nat.card T = 16 := (Nat.card_congr eT.toEquiv).symm.trans hS
  have he (s : S) : s ^ 2 = 1 ↔ (eT s) ^ 2 = 1 := by
    rw [← map_pow, ← eT.map_one, eT.injective.eq_iff]
  have hTsq : Nat.card {t : T // t ^ 2 = 1} ≤ 6 :=
    ((Nat.card_congr (eT.toEquiv.subtypeEquiv he)).symm.trans hsq).le
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 64 ∧
    HasSplitPresentation CyclicNine Q G
  let L (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 64 ∧
    HasSplitPresentation TernaryPlane Q G
  have hC : gWith C 576 ≤ 1068 * 64 := by
    refine (gWith_by_kernel_le _ 64 576 64 (split_transport_complement CyclicNine)
      cyclic_nine_order64_splits_le).trans ?_
    exact Nat.mul_le_mul_right 64 g_sixty_four_le_1068
  have hL : gWith L 576 ≤ 1068 * 16 ^ 5 := by
    refine (gWith_by_kernel_le _ 64 576 (16 ^ 5) (split_transport_complement TernaryPlane)
      (plane_nine_order64_splits_le T hT hTsq)).trans ?_
    exact Nat.mul_le_mul_right (16 ^ 5) g_sixty_four_le_1068
  let P (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 576 ⊆ classesWith C 576 ∪ classesWith L 576 := by
    rintro _ ⟨G, ⟨hG, N, hNormal, hN⟩, rfl⟩
    let : N.Normal := hNormal
    have hindex : N.index = 64 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 64 := hQ.symm.index_eq_card.symm.trans hindex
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
    _ ≤ (classesWith C 576 ∪ classesWith L 576).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith C 576 + gWith L 576 := Set.ncard_union_le _ _
    _ ≤ 1119947520 := by omega

end Erdos1160

/-- info: 'Erdos1160.order576_normal_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order576_normal_nine_le
