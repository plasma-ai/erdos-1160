module

public import Erdos1160.Order2448PairNormalizer
import Erdos1160.OrderOneThousandTwoHundredTwentyFourSharp
import Erdos1160.SmallSylowImagePrimeCounts
import all Erdos1160.MarkedMoverCount

/-!
# The nonsolvable classes at order 2448
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

private theorem order2448_faithful_model (G : FiniteGrp.{0}) (hG : Nat.card G = 2448)
    (hn : HasFaithfulOrder2448SylowAction G) :
    ∃ y : normalizer (zpowers order2448Multiplier : Set (Perm (Fin 18))),
      Nonempty (G ≃* ↥(order2448MarkedStabilizer ⊔ zpowers (y : Perm (Fin 18)))) := by
  obtain ⟨I, ⟨e⟩, hP, hSN, hScard, hS, htrans⟩ := exists_order2448_marked_image G hG hn
  obtain ⟨y, hy, ha, h0⟩ := exists_order2448_swap_mover hS hP htrans
  have hfix : order2448MarkedStabilizer ≤ stabilizer (Perm (Fin 18)) order1224MarkedPoint :=
    hS.symm ▸ inf_le_right
  have hEq := order2448PairStabilizer_eq_zpowers hP hSN hScard hfix
  exact ⟨⟨y, hEq ▸ order2448_swap_mem_pair_normalizer hS hy ha h0⟩,
    ⟨e.trans (MulEquiv.subgroupCongr (order2448_image_eq_sup_stabilizer hS hP hy ha))⟩⟩

/-- The marked two-point stabilizer leaves at most 128 faithful images. -/
theorem gWith_order2448_faithful_le :
    gWith HasFaithfulOrder2448SylowAction 2448 ≤ 128 := by
  classical
  let X := classesWith HasFaithfulOrder2448SylowAction 2448
  by_cases hX : X.Nonempty
  · obtain ⟨_, G, ⟨hG, hn⟩, _⟩ := hX
    obtain ⟨I, _, hP, hSN, hScard, hS, _⟩ := exists_order2448_marked_image G hG hn
    have hfix : order2448MarkedStabilizer ≤ stabilizer (Perm (Fin 18)) order1224MarkedPoint :=
      hS.symm ▸ inf_le_right
    have heq := order2448PairStabilizer_eq_zpowers hP hSN hScard hfix
    have hD : Nat.card (zpowers order2448Multiplier) = 8 := by
      rw [Nat.card_zpowers, orderOf_order2448Multiplier]
    have hN := card_normalizer_order2448Multiplier_le
    let S := order2448MarkedStabilizer
    let D := zpowers order2448Multiplier
    let N := normalizer (D : Set (Perm (Fin 18)))
    let J := D.subgroupOf N
    let Q := N ⧸ J
    have hDS : D ≤ S := by
      change zpowers order2448Multiplier ≤ S
      rw [← heq]
      change S ⊓ stabilizer (Perm (Fin 18)) (0 : Fin 18) ≤ S
      exact inf_le_left
    let rep (q : Q) : N := (QuotientGroup.mk_surjective q).choose
    have hrep (q : Q) : (rep q : Q) = q := (QuotientGroup.mk_surjective q).choose_spec
    let model (q : Q) := cls (FiniteGrp.of (↥(S ⊔ zpowers (rep q : Perm (Fin 18)))))
    have hcover : X ⊆ Set.range model := by
      rintro _ ⟨E, ⟨hE, hnone⟩, rfl⟩
      obtain ⟨y, ⟨e⟩⟩ := order2448_faithful_model E hE hnone
      let q : Q := y
      have heq : ((rep q : Perm (Fin 18)) : Perm (Fin 18) ⧸ S) = (y : Perm (Fin 18)) := by
        apply QuotientGroup.eq.mpr
        have hy := QuotientGroup.eq.mp (hrep q)
        exact hDS (show ((rep q : Perm (Fin 18))⁻¹ * (y : Perm (Fin 18))) ∈ D from hy)
      have hmodels : S ⊔ zpowers (rep q : Perm (Fin 18)) =
          S ⊔ zpowers (y : Perm (Fin 18)) := by
        simpa only [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] using
          closure_eq_of_same_coset S heq
      exact ⟨q, ((cls_eq_iff E _).mpr ⟨e.trans (MulEquiv.subgroupCongr hmodels.symm)⟩).symm⟩
    have hJ : Nat.card J = 8 :=
      (Nat.card_congr (subgroupOfEquivOfLe (show D ≤ N from Subgroup.le_normalizer)).toEquiv).trans hD
    have hp := J.card_mul_index
    rw [hJ, J.index_eq_card] at hp
    change 8 * Nat.card Q = Nat.card N at hp
    change Nat.card N ≤ 1024 at hN
    change X.ncard ≤ 128
    calc
      _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
      _ ≤ Nat.card Q := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ ≤ 128 := by omega
  · have he : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hX
    change X.ncard ≤ 128
    rw [he, Set.ncard_empty]
    decide

/-- The normal-involution and faithful-action branches bound the nonsolvable classes. -/
theorem gWith_order2448_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2448 ≤ 5329056896 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := classesWith (HasNormalPrime 2) 2448
  let B := classesWith HasFaithfulOrder2448SylowAction 2448
  have hsub : classesWith (fun G => ¬ Group.IsSolvable G) 2448 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
    rcases order2448_nonsolvable_sylow_cases G hG hns with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 5329056768 :=
    (normal_prime_classes_le_of_sylow_and_divisor_bound (p := 2) (a := 3) (m := 153) (b := 1)
      (by decide) (by decide +kernel)).trans
      (Nat.mul_le_mul_left 64 g_one_thousand_two_hundred_twenty_four_sharp_le)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 5329056896 := Nat.add_le_add hA gWith_order2448_faithful_le

end Erdos1160
