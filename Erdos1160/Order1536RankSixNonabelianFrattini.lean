module

public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.OrderEightOuterLifts
import Erdos1160.ElementaryExtensionCenterBound
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderEight
import Erdos1160.OrderEightAutomorphismCount
import Erdos1160.QuaternionEightCount

/-!
# Nonabelian Frattini kernels at rank six

The order-eight Frattini subgroup has one of two nonabelian models. Fixing
the action of its one active lift leaves one central fibre for each lift
square and pairwise swap.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

/-- Rank six with a nonabelian Frattini subgroup. -/
def RankSixNonabelianFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ ¬ IsMulCommutative (frattini P)

private abbrev BinarySix := Multiplicative (Fin 6 → ZMod 2)

private def binarySixVector (i : Fin 6) : BinarySix :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem binarySix_square (q : BinarySix) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def RankSixActionChart (N : Type) [Group N] (α : MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P BinarySix) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    (∀ i, S.rightHom (x i) = binarySixVector i) ∧
    ∀ i, S.conjAct (x i) = if i = 0 then α else 1

private theorem card_rank_six_swap_positions :
    Fintype.card (ElementarySwapPosition (Fin 6)) = 15 := by
  decide +kernel

private theorem rank_six_action_chart_classes_le (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) (α : MulAut N) :
    gWith (RankSixActionChart N α) 512 ≤ 2 ^ 21 := by
  have h := gWith_elementary_extension_chart_center_le (RankSixActionChart N α) 512
    (fun i : Fin 6 => if i = 0 then α else 1) (by
      rintro P _ ⟨S, x, hword, hq, hact⟩
      exact ⟨S, x, hword, hact, fun i => binarySix_square (S.rightHom (x i)),
        fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, card_rank_six_swap_positions] at h
  exact h.trans (Nat.pow_le_pow_left (card_center_nonabelian_order_eight_le hN hnc) _)

private theorem binary_six_extension_classes_le (N : Type) [Group N] [Finite N]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) :
    gWith (fun P => Nonempty (GroupExtension N P BinarySix)) 512 ≤ Nat.card (MulAut N) * 2 ^ 21 := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Fintype (MulAut N) := Fintype.ofFinite _
  have h := Higman.gWith_le_sum_of_order_cover (RankSixActionChart N)
    (P := fun P => Nonempty (GroupExtension N P BinarySix)) (n := 512) (by
      rintro P _ ⟨S⟩
      obtain ⟨T, x, α, hword, hq, hact⟩ := exists_order_eight_normalized_binary_lifts 5 hN hnc S
      exact ⟨α, T, x, hword, hq, hact⟩)
  calc
    _ ≤ ∑ α : MulAut N, gWith (RankSixActionChart N α) 512 := h
    _ ≤ ∑ _ : MulAut N, (2 : ℕ) ^ 21 :=
      Finset.sum_le_sum fun α _ => rank_six_action_chart_classes_le N hN hnc α
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- At most 67,108,864 groups of order 512 have rank six and nonabelian Frattini subgroup. -/
theorem order512_rank_six_nonabelian_frattini_classes_le :
    gWith RankSixNonabelianFrattini 512 ≤ 67108864 := by
  let A := classesWith (fun P => Nonempty (GroupExtension (DihedralGroup 4) P BinarySix)) 512
  let B := classesWith (fun P => Nonempty (GroupExtension (QuaternionGroup 2) P BinarySix)) 512
  have hcover : classesWith RankSixNonabelianFrattini 512 ⊆ A ∪ B := by
    rintro _ ⟨P, ⟨hP, hr, hnc⟩, rfl⟩
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
    have hN : Nat.card (frattini P) = 8 := by
      have h := (frattini P).card_mul_index
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
      omega
    obtain ⟨e⟩ := frattini_binary_coordinates hp
    let e' : (P ⧸ frattini P) ≃* BinarySix := by
      change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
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
  have hA : A.ncard ≤ 8 * 2 ^ 21 :=
    (binary_six_extension_classes_le _ hD hDn).trans
      (Nat.mul_le_mul_right _ card_mulAut_dihedral_four_le)
  have hB : B.ncard ≤ 24 * 2 ^ 21 :=
    (binary_six_extension_classes_le _ hQ hQn).trans
      (Nat.mul_le_mul_right _ card_mulAut_quaternion_two_le)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 8 * 2 ^ 21 + 24 * 2 ^ 21 := Nat.add_le_add hA hB
    _ = _ := rfl

/-- The rank-six normal Sylow two branch with nonabelian Frattini subgroup
contributes at most 2,751,463,424 classes at order 1536. -/
theorem normal_sylow_two_order_1536_rank_six_nonabelian_frattini_le :
    gWith (HasNormalSylowTwoKernel RankSixNonabelianFrattini) 1536 ≤ 2751463424 := by
  have h := normal_sylow_two_kernel_classes_le_of_frattini RankSixNonabelianFrattini 9 41
    (fun P _ hP => by rw [hP.1, Higman.factorization_glCard_three]; decide +kernel)
  exact h.trans (Nat.mul_le_mul_left _ order512_rank_six_nonabelian_frattini_classes_le)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_six_nonabelian_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_six_nonabelian_frattini_classes_le

/-- info: 'Erdos1160.normal_sylow_two_order_1536_rank_six_nonabelian_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order_1536_rank_six_nonabelian_frattini_le
