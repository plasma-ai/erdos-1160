module

public import Erdos1160.Classes
import all Erdos1160.Order144NormalNine
import Erdos1160.ConjugateTupleActionCount
import Erdos1160.ConjugateTupleOrbitEquiv
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.SplitActionCount
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.TernarySylowTwoTripleOrbits

/-!
# Groups of order 288 with a normal subgroup of order nine

The complements have order 32. The plane kernel actions are counted
separately for small and large complement rank.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

private abbrev CyclicNine := FiniteGrp.of (Multiplicative (ZMod 9))
private abbrev TernaryPlane := FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))

private theorem split_transport_complement (N Q Q' G : FiniteGrp.{0}) (e : Q' ≃* Q) :
    HasSplitPresentation N Q G → HasSplitPresentation N Q' G := by
  rintro ⟨φ, ⟨u⟩⟩
  exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl N) e.symm)⟩⟩

private theorem order_thirty_two_rank_five_sq_eq_one (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 32) (hrank : Group.rank Q = 5) (x : Q) : x ^ 2 = 1 := by
  have hp : IsPGroup 2 Q := IsPGroup.of_card (n := 5) hQ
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
  exact (by decide +kernel : ∀ a : ZMod 2, a + a = 0) _

private theorem cyclic_nine_thirty_two_splits_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 32) :
    gWith (HasSplitPresentation CyclicNine Q) 288 ≤ 32 := by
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
  exact gWith_split_le_of_sylow_aut CyclicNine Q 288 2 5 (IsPGroup.of_card (n := 5) hQ)
    (rank_le_of_card_two_pow Q hQ) S hS (by decide)

private theorem plane_nine_thirty_two_splits_le [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut TernaryPlane)) (hS : Nat.card S = 16)
    (hsq : Nat.card {s : S // s ^ 2 = 1} ≤ 6) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 32) :
    gWith (HasSplitPresentation TernaryPlane Q) 288 ≤ 65536 := by
  have hP : IsPGroup 2 Q := IsPGroup.of_card (n := 5) hQ
  by_cases hrank : Group.rank Q ≤ 4
  · exact gWith_split_le_of_sylow_aut TernaryPlane Q 288 16 4 hP hrank S hS.le (by decide)
  · have hR : Group.rank Q = 5 := by
      have h := rank_le_of_card_two_pow Q (a := 5) hQ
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
        card_square_one_action_hom_le (order_thirty_two_rank_five_sq_eq_one Q hQ hR)
      _ ≤ 6 ^ Group.rank Q := Nat.pow_le_pow_left hsq _
      _ ≤ 65536 := by rw [hR]; decide

/-- At most 531,712 groups of order 288 have a normal subgroup of order nine. -/
theorem gWith_normal_nine_two_hundred_eighty_eight_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 288 ≤
      531712 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, hsq, horbit⟩ := exists_sylow_two_ternary_two_triple_orbits
  let e : GL (Fin 2) (ZMod 3) ≃* MulAut TernaryPlane := ternaryPlaneAutEquiv
  let T : Sylow 2 (MulAut TernaryPlane) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eT : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  have hT : Nat.card T = 16 := (Nat.card_congr eT.toEquiv).symm.trans hS
  have he (s : S) : s ^ 2 = 1 ↔ (eT s) ^ 2 = 1 := by
    rw [← map_pow, ← eT.map_one, eT.injective.eq_iff]
  have hTsq : Nat.card {t : T // t ^ 2 = 1} ≤ 6 :=
    ((Nat.card_congr (eT.toEquiv.subtypeEquiv he)).symm.trans hsq).le
  have hTorbit : Nat.card (MulAction.orbitRel.Quotient (ConjAct T) (Fin 3 → T)) ≤ 736 :=
    ((card_conj_tuple_orbits_congr eT 3).symm.trans horbit).le
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧
    HasSplitPresentation CyclicNine Q G
  let L (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧
    Group.rank Q ≤ 3 ∧ HasSplitPresentation TernaryPlane Q G
  let H (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧
    4 ≤ Group.rank Q ∧ HasSplitPresentation TernaryPlane Q G
  have hC : gWith C 288 ≤ 95 * 32 := by
    refine (gWith_by_kernel_le _ 32 288 32 (split_transport_complement CyclicNine)
      cyclic_nine_thirty_two_splits_le).trans ?_
    exact Nat.mul_le_mul_right 32 g_thirty_two_le_ninety_five
  have hL : gWith L 288 ≤ 95 * 736 := by
    refine (gWith_by_restricted_kernel_le (fun Q => Group.rank Q ≤ 3)
      (HasSplitPresentation TernaryPlane) 32 288 736 (split_transport_complement TernaryPlane)
      (fun Q hQ hRank => ?_)).trans ?_
    · exact fixed_hall_action_classes_le_of_conj_tuple_orbits TernaryPlane Q 288 5
        hQ hRank T hTorbit
    · have hsub : gWith (fun Q => Group.rank Q ≤ 3) 32 ≤ g 32 :=
        Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 32)
      exact Nat.mul_le_mul_right 736 (hsub.trans g_thirty_two_le_ninety_five)
  have hH : gWith H 288 ≤ 7 * 65536 := by
    refine (gWith_by_restricted_kernel_le (fun Q => 4 ≤ Group.rank Q)
      (HasSplitPresentation TernaryPlane) 32 288 65536 (split_transport_complement TernaryPlane)
      (fun Q hQ _ => plane_nine_thirty_two_splits_le T hT hTsq Q hQ)).trans ?_
    exact Nat.mul_le_mul_right 65536 g_thirty_two_rank_ge_four_le_seven
  let P (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 288 ⊆ classesWith C 288 ∪ (classesWith L 288 ∪ classesWith H 288) := by
    rintro _ ⟨G, ⟨hG, N, hNormal, hN⟩, rfl⟩
    let : N.Normal := hNormal
    have hindex : N.index = 32 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 32 := hQ.symm.index_eq_card.symm.trans hindex
    let u := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with h | h
    · obtain ⟨v⟩ := h
      let w : N ≃* CyclicNine := v
      let t := u.trans (SemidirectProduct.congr' w (MulEquiv.refl Q))
      exact Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨t⟩⟩, rfl⟩
    · obtain ⟨v⟩ := h
      let w : N ≃* TernaryPlane := v
      let t := u.trans (SemidirectProduct.congr' w (MulEquiv.refl Q))
      by_cases hrank : Group.rank Q ≤ 3
      · exact Or.inr (Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, hrank, _, ⟨t⟩⟩, rfl⟩)
      · have hR : 4 ≤ Group.rank Q := by omega
        exact Or.inr (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, hR, _, ⟨t⟩⟩, rfl⟩)
  calc
    _ ≤ (classesWith C 288 ∪ (classesWith L 288 ∪ classesWith H 288)).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union (classesWith_finite _ _)))
    _ ≤ gWith C 288 + (gWith L 288 + gWith H 288) :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 531712 := by omega

/-- info: 'Erdos1160.gWith_normal_nine_two_hundred_eighty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_nine_two_hundred_eighty_eight_le

end Erdos1160
