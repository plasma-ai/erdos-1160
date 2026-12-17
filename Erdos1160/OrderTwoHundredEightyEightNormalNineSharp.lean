module

public import Erdos1160.Classes

import all Erdos1160.FrattiniCoordinates
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderTwoHundredEightyEightNormalNine
import all Erdos1160.OrderTwicePrimeSquare
import all Erdos1160.TernarySylowTwoMatrices
import Erdos1160.ConjugateTupleActionCount
import Erdos1160.ConjugateTupleOrbitEquiv
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.RestrictedKernelCount
import Erdos1160.SplitActionCount
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.TernarySylowTwoTripleOrbits

/-!
# Normal order-nine kernels at order 288

An order-32 complement of rank four has a Frattini subgroup of order two.
Once one nontrivial generator square is recorded, all the other generator
images lie in prescribed square fibers of the ternary Sylow subgroup.
-/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

set_option maxRecDepth 10000 in
private theorem ternary_two_square_code_count :
    ∀ z : Code, Fintype.card {t : Code // codeMul t t = z} ≤ 6 := by
  decide +kernel

private theorem ternary_two_square_fiber_le (z : ternaryTwoSubgroup) :
    Nat.card {t : ternaryTwoSubgroup // t ^ 2 = z} ≤ 6 := by
  let q := codeEquiv.symm z
  have h (t : Code) : codeMul t t = q ↔ (codeEquiv t) ^ 2 = z := by
    have hm : codeEquiv (codeMul t t) = (codeEquiv t) ^ 2 := by
      apply Subtype.ext
      exact (codeUnit_mul t t).symm.trans (pow_two _).symm
    rw [← codeEquiv.injective.eq_iff, hm, show codeEquiv q = z from codeEquiv.apply_symm_apply z]
  rw [← Nat.card_congr (codeEquiv.subtypeEquiv h), Nat.card_eq_fintype_card]
  exact ternary_two_square_code_count q

private theorem sylow_two_ternary_plane_square_fiber_le [Fact (Nat.Prime 2)]
    (S : Sylow 2 (GL (Fin 2) (ZMod 3))) (z : S) :
    Nat.card {t : S // t ^ 2 = z} ≤ 6 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  let P : Sylow 2 (GL (Fin 2) (ZMod 3)) := hp.toSylow (by rw [hindex]; decide)
  let e : S ≃* P := S.equiv P
  have h (x : S) : x ^ 2 = z ↔ (e x) ^ 2 = e z := by
    rw [← map_pow, e.injective.eq_iff]
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv h)).le.trans (ternary_two_square_fiber_le (e z))

private theorem card_rank_four_actions_of_square_fibers {S : Type*} [Group S] [Finite S]
    (hS : Nat.card S = 16) (hSq : ∀ z : S, Nat.card {t : S // t ^ 2 = z} ≤ 6)
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 32) (hR : Group.rank Q = 4) :
    Nat.card (Q →* S) ≤ 3456 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 Q := IsPGroup.of_card (n := 5) hQ
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec Q
  rw [hR] at hs
  by_cases hall : ∀ x ∈ s, (x : Q) ^ 2 = 1
  · let A := {x : S // x ^ 2 = 1}
    let code (f : Q →* S) (i : s) : A :=
      ⟨f i, by rw [← map_pow, hall i i.property, map_one]⟩
    have hinj : Function.Injective code := by
      intro f g h
      exact MonoidHom.eq_of_eqOn_dense hgen fun x hx =>
        congrArg Subtype.val (congrFun h ⟨x, hx⟩)
    calc
      _ ≤ Nat.card (s → A) := Nat.card_le_card_of_injective code hinj
      _ = Nat.card A ^ 4 := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe, hs]
      _ ≤ 6 ^ 4 := Nat.pow_le_pow_left (hSq 1) _
      _ ≤ 3456 := by decide
  push Not at hall
  obtain ⟨x, hx, hxsq⟩ := hall
  let i₀ : s := ⟨x, hx⟩
  let R := {i : s // i ≠ i₀}
  have hRc : Nat.card R = 3 := by
    have hcard : Nat.card (Option R) = 4 :=
      (Nat.card_congr (Equiv.optionSubtypeNe i₀)).trans (by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs])
    rw [Finite.card_option] at hcard
    omega
  have hfr := (frattini Q).card_mul_index
  rw [(frattini Q).index_eq_card, card_frattini_quotient_two_pow_rank hp, hR, hQ] at hfr
  have hfrcard : Nat.card (frattini Q) = 2 := by omega
  let z : frattini Q := ⟨x ^ 2, sq_mem_frattini_of_isPGroup_two hp x⟩
  have hz : z ≠ 1 := fun h => hxsq (congrArg Subtype.val h)
  obtain ⟨t, _, ht⟩ := (Nat.card_eq_two_iff' (1 : frattini Q)).mp hfrcard
  have hsq (y : Q) : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
    let w : frattini Q := ⟨y ^ 2, sq_mem_frattini_of_isPGroup_two hp y⟩
    by_cases hw : w = 1
    · exact Or.inl (congrArg Subtype.val hw)
    · exact Or.inr (congrArg Subtype.val ((ht w hw).trans (ht z hz).symm))
  let B (c : S) (i : R) : S := if (i.val : Q) ^ 2 = 1 then 1 else c ^ 2
  let A (c : S) (i : R) := {y : S // y ^ 2 = B c i}
  let code (f : Q →* S) : Σ c : S, ∀ i : R, A c i :=
    ⟨f x, fun i => ⟨f i.val, by
      unfold B
      split
      · rename_i h
        rw [← map_pow, h, map_one]
      · rename_i h
        rw [← map_pow, ← map_pow, (hsq (i.val : Q)).resolve_left h]⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro y hy
    by_cases hiy : (⟨y, hy⟩ : s) = i₀
    · have he : y = x := congrArg Subtype.val hiy
      simpa only [he] using congrArg Sigma.fst h
    · let i : R := ⟨⟨y, hy⟩, hiy⟩
      exact congrArg (fun p : Σ c : S, ∀ i : R, A c i => (p.2 i).val) h
  have hlim (c : S) : Nat.card (∀ i : R, A c i) ≤ 6 ^ 3 := by
    let e (i : R) : A c i ↪ Fin 6 :=
      (Finite.equivFin (A c i)).toEmbedding.trans (Fin.castLEEmb (hSq (B c i)))
    let encode (f : ∀ i : R, A c i) (i : R) := e i (f i)
    have hi : Function.Injective encode := fun _ _ h =>
      funext fun i => (e i).injective (congrFun h i)
    calc
      _ ≤ Nat.card (R → Fin 6) := Nat.card_le_card_of_injective encode hi
      _ = 6 ^ 3 := by rw [Nat.card_fun, Nat.card_fin, hRc]
  let : Fintype S := Fintype.ofFinite S
  calc
    _ ≤ Nat.card (Σ c : S, ∀ i : R, A c i) := Nat.card_le_card_of_injective code hinj
    _ = ∑ c : S, Nat.card (∀ i : R, A c i) := Nat.card_sigma
    _ ≤ ∑ _ : S, 6 ^ 3 := sum_le_sum fun c _ => hlim c
    _ = 3456 := by
      rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, hS]
      decide

private theorem g_thirty_two_rank_five_le_one :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 32 ≤ 1 := by
  let B := FiniteGrp.of (Multiplicative (Fin 5 → ZMod 2))
  have hcover : classesWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 32 ⊆ {cls B} := by
    rintro _ ⟨Q, ⟨hQ, hR⟩, rfl⟩
    have hP : IsPGroup 2 Q := IsPGroup.of_card (n := 5) hQ
    obtain ⟨e⟩ := frattini_binary_coordinates hP
    have hsize : Nat.card Q = Nat.card (Q ⧸ frattini Q) := by
      rw [card_frattini_quotient_two_pow_rank hP, hR, hQ]
      decide
    let q := QuotientGroup.mk' (frattini Q)
    have hbij : Function.Bijective q :=
      (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
    rw [hR] at e
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff Q B).mpr ⟨(MulEquiv.ofBijective q hbij).trans e⟩)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private theorem plane_nine_thirty_two_rank_actions_le [Fact (Nat.Prime 2)]
    (S : Sylow 2 (MulAut TernaryPlane)) (B : ℕ) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 32)
    (hB : Nat.card (Q →* S) ≤ B) : gWith (HasSplitPresentation TernaryPlane Q) 288 ≤ B := by
  let : Finite (MulAut TernaryPlane) := Finite.of_injective
    (fun e : MulAut TernaryPlane => (e : TernaryPlane → TernaryPlane)) DFunLike.coe_injective
  let : Finite (Q →* S) := Finite.of_injective
    (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
  exact gWith_split_le_of_representatives TernaryPlane Q 288 B
    ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, hB,
      exists_sylow_action_representatives (IsPGroup.of_card (n := 5) hQ) S⟩

/-- At most 104,928 groups of order 288 have a normal subgroup of order nine. -/
theorem gWith_normal_nine_two_hundred_eighty_eight_le_104928 :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 288 ≤
      104928 := by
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
  have hTsqAll (z : T) : Nat.card {t : T // t ^ 2 = z} ≤ 6 := by
    have he' (s : S) : s ^ 2 = eT.symm z ↔ (eT s) ^ 2 = z := by
      rw [← map_pow]
      conv_rhs => rw [← eT.apply_symm_apply z]
      rw [eT.injective.eq_iff]
    exact (Nat.card_congr (eT.toEquiv.subtypeEquiv he')).symm.le.trans
      (sylow_two_ternary_plane_square_fiber_le S (eT.symm z))
  have hTorbit : Nat.card (MulAction.orbitRel.Quotient (ConjAct T) (Fin 3 → T)) ≤ 736 :=
    ((card_conj_tuple_orbits_congr eT 3).symm.trans horbit).le
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧
    HasSplitPresentation CyclicNine Q G
  let L (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧
    Group.rank Q ≤ 3 ∧ HasSplitPresentation TernaryPlane Q G
  let H (d : ℕ) (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧
    Group.rank Q = d ∧ HasSplitPresentation TernaryPlane Q G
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
  have hH4 : gWith (H 4) 288 ≤ 7 * 3456 := by
    refine (gWith_by_restricted_kernel_le (fun Q => Group.rank Q = 4)
      (HasSplitPresentation TernaryPlane) 32 288 3456 (split_transport_complement TernaryPlane)
      (fun Q hQ hr => plane_nine_thirty_two_rank_actions_le T 3456 Q hQ
        (card_rank_four_actions_of_square_fibers hT hTsqAll Q hQ hr))).trans ?_
    have hsub : gWith (fun Q => Group.rank Q = 4) 32 ≤ gWith (fun Q => 4 ≤ Group.rank Q) 32 :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => ⟨h.1, h.2.ge⟩) (classesWith_finite _ _)
    exact Nat.mul_le_mul_right 3456 (hsub.trans g_thirty_two_rank_ge_four_le_seven)
  have hH5 : gWith (H 5) 288 ≤ 7776 := by
    refine (gWith_by_restricted_kernel_le (fun Q => Group.rank Q = 5)
      (HasSplitPresentation TernaryPlane) 32 288 7776 (split_transport_complement TernaryPlane)
      (fun Q hQ hr => plane_nine_thirty_two_rank_actions_le T 7776 Q hQ ?_)).trans ?_
    · calc
        _ ≤ Nat.card {s : T // s ^ 2 = 1} ^ Group.rank Q :=
          card_square_one_action_hom_le (order_thirty_two_rank_five_sq_eq_one Q hQ hr)
        _ ≤ 6 ^ Group.rank Q := Nat.pow_le_pow_left hTsq _
        _ = 7776 := by rw [hr]; decide
    · exact (Nat.mul_le_mul_right 7776 g_thirty_two_rank_five_le_one).trans_eq (one_mul _)
  let P (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  let Small := classesWith C 288
  let Low := classesWith L 288
  let Four := classesWith (H 4) 288
  let Five := classesWith (H 5) 288
  have hcover : classesWith P 288 ⊆ Small ∪ (Low ∪ (Four ∪ Five)) := by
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
      · have hle := rank_le_of_card_two_pow (FiniteGrp.of Q) (a := 5) hQcard
        by_cases h4 : Group.rank Q = 4
        · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, h4, _, ⟨t⟩⟩, rfl⟩))
        · have h5 : Group.rank Q = 5 := by
            change Group.rank Q ≤ 5 at hle
            omega
          exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, h5, _, ⟨t⟩⟩, rfl⟩))
  calc
    _ ≤ (Small ∪ (Low ∪ (Four ∪ Five))).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))))
    _ ≤ gWith C 288 + (gWith L 288 + (gWith (H 4) 288 + gWith (H 5) 288)) := by
      exact (Set.ncard_union_le Small _).trans (Nat.add_le_add_left
        ((Set.ncard_union_le Low _).trans (Nat.add_le_add_left (Set.ncard_union_le Four Five) _)) _)
    _ ≤ 104928 := by omega

/--
info: 'Erdos1160.gWith_normal_nine_two_hundred_eighty_eight_le_104928' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_nine_two_hundred_eighty_eight_le_104928

end Erdos1160
