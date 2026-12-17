module

public import Erdos1160.FrattiniCoordinates
public import Erdos1160.OrderEightOuterLifts
import Erdos1160.ElementaryExtensionCenterBound
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderEight
import Erdos1160.OrderEightAutomorphismCount
import Erdos1160.QuaternionEightCount

/-!
# Nonabelian Frattini kernels at rank seven

The order-eight Frattini subgroup has one of two nonabelian models. Fixing
the action of its one active lift leaves one central fibre for each lift
square and pairwise swap.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

/-- Rank seven with a nonabelian Frattini subgroup. -/
def RankSevenNonabelianFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 7 ∧ ¬ IsMulCommutative (frattini P)

private abbrev BinarySeven := Multiplicative (Fin 7 → ZMod 2)

private def binarySevenVector (i : Fin 7) : BinarySeven :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem binarySeven_square (q : BinarySeven) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def RankSevenActionChart (N : Type) [Group N] (α : MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P BinarySeven) (x : Fin 7 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    (∀ i, S.rightHom (x i) = binarySevenVector i) ∧
    ∀ i, S.conjAct (x i) = if i = 0 then α else 1

private theorem card_rank_seven_swap_positions :
    Fintype.card (ElementarySwapPosition (Fin 7)) = 21 := by
  decide +kernel

private theorem rank_seven_action_chart_classes_le (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) (α : MulAut N) :
    gWith (RankSevenActionChart N α) 1024 ≤ 2 ^ 28 := by
  have h := gWith_elementary_extension_chart_center_le (RankSevenActionChart N α) 1024
    (fun i : Fin 7 => if i = 0 then α else 1) (by
      rintro P _ ⟨S, x, hword, hq, hact⟩
      exact ⟨S, x, hword, hact, fun i => binarySeven_square (S.rightHom (x i)),
        fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, card_rank_seven_swap_positions] at h
  exact h.trans (Nat.pow_le_pow_left (card_center_nonabelian_order_eight_le hN hnc) _)

private theorem binary_seven_extension_classes_le (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) :
    gWith (fun P => Nonempty (GroupExtension N P BinarySeven)) 1024 ≤ Nat.card (MulAut N) * 2 ^ 28 := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Fintype (MulAut N) := Fintype.ofFinite _
  have h := Higman.gWith_le_sum_of_order_cover (RankSevenActionChart N)
    (P := fun P => Nonempty (GroupExtension N P BinarySeven)) (n := 1024) (by
      rintro P _ ⟨S⟩
      obtain ⟨T, x, α, hword, hq, hact⟩ := exists_order_eight_normalized_binary_lifts 6 hN hnc S
      exact ⟨α, T, x, hword, hq, hact⟩)
  calc
    _ ≤ ∑ α : MulAut N, gWith (RankSevenActionChart N α) 1024 := h
    _ ≤ ∑ _ : MulAut N, (2 : ℕ) ^ 28 :=
      Finset.sum_le_sum fun α _ => rank_seven_action_chart_classes_le N hN hnc α
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- At most 8,589,934,592 groups of order 1024 have rank seven and nonabelian Frattini subgroup. -/
theorem order1024_rank_seven_nonabelian_frattini_classes_le :
    gWith RankSevenNonabelianFrattini 1024 ≤ 8589934592 := by
  let A := classesWith (fun P => Nonempty (GroupExtension (DihedralGroup 4) P BinarySeven)) 1024
  let B := classesWith (fun P => Nonempty (GroupExtension (QuaternionGroup 2) P BinarySeven)) 1024
  have hcover : classesWith RankSevenNonabelianFrattini 1024 ⊆ A ∪ B := by
    rintro _ ⟨P, ⟨hP, hr, hnc⟩, rfl⟩
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
    have hN : Nat.card (frattini P) = 8 := by
      have h := (frattini P).card_mul_index
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
      omega
    obtain ⟨e⟩ := frattini_binary_coordinates hp
    let e' : (P ⧸ frattini P) ≃* BinarySeven := by
      change (P ⧸ frattini P) ≃* Multiplicative (Fin 7 → ZMod 2)
      rw [← hr]
      exact e
    let S := extensionOfQuotient (frattini P) e'
    have hexcl {N : Type} [CommGroup N] (u : frattini P ≃* N) : False :=
      hnc ⟨⟨fun a b => u.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    rcases order_eight_models (frattini P) hN with hu | hu | hu | hu | hu <;> obtain ⟨u⟩ := hu
    · exact (hexcl u).elim
    · exact (hexcl u).elim
    · exact (hexcl u).elim
    · exact Or.inl ⟨P, ⟨hP, ⟨changeKernel u.symm S⟩⟩, rfl⟩
    · exact Or.inr ⟨P, ⟨hP, ⟨changeKernel u.symm S⟩⟩, rfl⟩
  have hD : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hDn : ¬ IsMulCommutative (DihedralGroup 4) := fun h =>
    (by decide +kernel : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1) (h.is_comm.comm _ _)
  have hQn : ¬ IsMulCommutative (QuaternionGroup 2) := fun h =>
    (by decide +kernel : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1) (h.is_comm.comm _ _)
  have hA : A.ncard ≤ 8 * 2 ^ 28 :=
    (binary_seven_extension_classes_le _ hD hDn).trans
      (Nat.mul_le_mul_right _ card_mulAut_dihedral_four_le)
  have hB : B.ncard ≤ 24 * 2 ^ 28 :=
    (binary_seven_extension_classes_le _ hQ hQn).trans
      (Nat.mul_le_mul_right _ card_mulAut_quaternion_two_le)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 8 * 2 ^ 28 + 24 * 2 ^ 28 := Nat.add_le_add hA hB
    _ = _ := rfl

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_seven_nonabelian_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_seven_nonabelian_frattini_classes_le
