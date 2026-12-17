module

public import Erdos1160.OrderThirtyTwoRankChartCenterCount
public import Erdos1160.OrderThirtyTwoOuterSylowRankBound
public import Erdos1160.RankFiveOuterSylowCount
public import Erdos1160.ElementaryBinaryProductCensus

import all Erdos1160.OrderThirtyTwoRankChartCenterCount
import all Erdos1160.QuaternionFrattiniImage
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Rank-five groups with a nonabelian Frattini kernel and small center

The ranked order-thirty-two models reduce the proof to a finite sum.
Each small center gives an outer Sylow bound and at most four choices
in each central relation fibre.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup Finset
open scoped commutatorElement

namespace Erdos1160

/-- The order-1024 rank-five branch with a nonabelian Frattini subgroup
whose center has at most four elements. -/
def RankFiveNonabelianSmallCenterFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ ¬ IsMulCommutative (frattini P) ∧
    Nat.card (center (frattini P)) ≤ 4

private abbrev Q := Multiplicative (Fin 5 → ZMod 2)

private def profileCap (d : ℕ) : ℕ := if d = 2 then 67 else if d = 3 then 2824 else 29084

private theorem rank_bounds_order_thirty_two {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hnc : ¬ IsMulCommutative N) :
    2 ≤ Group.rank N ∧ Group.rank N ≤ 4 := by
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 5) hN
  have hQ := card_frattini_quotient_two_pow_rank hp
  have hD := (frattini N).card_quotient_dvd_card
  rw [hQ, hN] at hD
  have hd : Group.rank N ≤ 5 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hD
  constructor
  · by_contra! h
    let : IsCyclic N := isCyclic_of_rank_le_one (by omega)
    exact hnc IsCyclic.isMulCommutative
  · by_contra! h
    have hd₅ : Group.rank N = 5 := by omega
    have hΦcard := (frattini N).card_mul_index
    rw [(frattini N).index_eq_card, hQ, hd₅, hN] at hΦcard
    have hone : Nat.card (frattini N) = 1 := by omega
    have hbot : frattini N = ⊥ := Subgroup.eq_bot_of_card_eq (frattini N) hone
    apply hnc
    apply isMulCommutative_iff.mpr
    intro a b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hab : ⁅a, b⁆ ∈ exponentTwoLayer (⊤ : Subgroup N) :=
      mem_sup_left (commutator_mem_commutator (mem_top a) (mem_top b))
    rw [exponentTwoLayer_top_eq_frattini hp, hbot] at hab
    exact Subgroup.mem_bot.mp hab

private theorem small_center_outer_image_card {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) ≤ 4) (hd₂ : 2 ≤ Group.rank N)
    (hd₄ : Group.rank N ≤ 4)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)) :
    Nat.card {H : Subgroup S // (∀ a : H, a ^ 2 = 1) ∧ Nat.card H ≤ 32} ≤
      profileCap (Group.rank N) := by
  have h := eight_mul_card_sylow_outer_order_thirty_two_le hN hZ S
  have hd : Group.rank N = 2 ∨ Group.rank N = 3 ∨ Group.rank N = 4 := by omega
  rcases hd with hd | hd | hd
  · have he : 2 ^ ((5 - Group.rank N) * Group.rank N + (Group.rank N).choose 2) = 128 := by
      rw [hd]
      decide +kernel
    rw [he] at h
    have hs : Nat.card S ≤ 16 := by omega
    simpa [profileCap, hd] using card_elementarySubgroups_le_67 hs
  · have he : 2 ^ ((5 - Group.rank N) * Group.rank N + (Group.rank N).choose 2) = 512 := by
      rw [hd]
      decide +kernel
    rw [he] at h
    have hs : Nat.card S ≤ 64 := by omega
    simpa [profileCap, hd] using card_elementarySubgroups_le_2824 hs
  · have he : 2 ^ ((5 - Group.rank N) * Group.rank N + (Group.rank N).choose 2) = 1024 := by
      rw [hd]
      decide +kernel
    rw [he] at h
    have hs : Nat.card S ≤ 128 := by omega
    simpa [profileCap, hd] using card_elementarySubgroups_le_29084 hs

private theorem small_center_order32_kernel_classes_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) ≤ 4) (hd₂ : 2 ≤ Group.rank N)
    (hd₄ : Group.rank N ≤ 4) :
    gWith (fun P => Nonempty (GroupExtension N P Q)) 1024 ≤
      profileCap (Group.rank N) * 4 ^ 15 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) := default
  let Small := {H : Subgroup S // (∀ a : H, a ^ 2 = 1) ∧ Nat.card H ≤ 32}
  let : Finite (Subgroup S) :=
    Finite.of_injective (fun H : Subgroup S => (H : Set S)) SetLike.coe_injective
  let e := Finite.equivFin Small
  let k := profileCap (Group.rank N)
  let F (j : Fin k) : Subgroup S :=
    if h : j.val < Nat.card Small then (e.symm ⟨j.val, h⟩).val else ⊥
  have hk : Nat.card Small ≤ k := small_center_outer_image_card hN hZ hd₂ hd₄ S
  have hcover (H : Subgroup S) (hH : ∀ a : H, a ^ 2 = 1) (hc : Nat.card H ≤ 32) :
      ∃ j, H = F j := by
    let a : Small := ⟨H, hH, hc⟩
    let j := Fin.castLE hk (e a)
    have hj : j.val < Nat.card Small := (e a).isLt
    refine ⟨j, ?_⟩
    change H = if h : j.val < Nat.card Small then (e.symm ⟨j.val, h⟩).val else ⊥
    rw [dite_eq_left hj]
    change H = (e.symm (e a)).val
    rw [e.symm_apply_apply]
  exact (binary_five_extension_classes_le_of_outer_sylow_images 1024 S F hcover).trans
    (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hZ 15))

private def eligible (j : Fin 95) : Prop :=
  orderThirtyTwoRankCenterSize j ≤ 4 ∧ 2 ≤ (orderThirtyTwoRankChart j).rank ∧
    (orderThirtyTwoRankChart j).rank ≤ 4

private instance eligibleDecidable (j : Fin 95) : Decidable (eligible j) := by
  unfold eligible
  infer_instance

private def budget (j : Fin 95) : ℕ := profileCap (orderThirtyTwoRankChart j).rank * 4 ^ 15

private theorem eligible_budgets_sum :
    (∑ j ∈ Finset.univ.filter eligible, budget j) = 142662707445760 := by
  decide +kernel

/-- The full small-center nonabelian Frattini branch at rank five. -/
theorem order1024_rank_five_nonabelian_small_center_frattini_le :
    gWith RankFiveNonabelianSmallCenterFrattini 1024 ≤ 142662707445760 := by
  let I := {j : Fin 95 // eligible j}
  let C (j : I) (P : FiniteGrp.{0}) : Prop :=
    Nonempty (GroupExtension (OrderThirtyTwoRankModel j.val) P Q)
  have hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 1024 →
      RankFiveNonabelianSmallCenterFrattini P → ∃ j : I, C j P := by
    rintro P hP ⟨hr, hnc, hZ⟩
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
    have hN : Nat.card (frattini P) = 32 := by
      have h := (frattini P).card_mul_index
      rw [(frattini P).index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
      omega
    obtain ⟨h₂, h₄⟩ := rank_bounds_order_thirty_two hN hnc
    obtain ⟨j, hj, _, ⟨e⟩⟩ := order_thirty_two_low_rank_chart_cover (frattini P) hN h₄
    have hZj : Nat.card (center (OrderThirtyTwoRankModel j)) ≤ 4 :=
      (Nat.card_congr (Subgroup.centerCongr e.symm).toEquiv).trans_le hZ
    have h₀ : eligible j :=
      ⟨(card_center_orderThirtyTwoRankModel j).symm.trans_le hZj, hj.symm ▸ h₂, hj.symm ▸ h₄⟩
    obtain ⟨u⟩ := frattini_binary_coordinates hp
    let v : (P ⧸ frattini P) ≃* Q := by
      change P ⧸ frattini P ≃* Multiplicative (Fin 5 → ZMod 2)
      rw [← hr]
      exact u
    exact ⟨⟨j, h₀⟩, ⟨changeKernel e.symm (extensionOfQuotient (frattini P) v)⟩⟩
  have hbound (j : I) : gWith (C j) 1024 ≤ budget j.val := by
    have hN : Nat.card (OrderThirtyTwoRankModel j.val) = 32 :=
      (Nat.card_congr (orderThirtyTwoRankEquiv j.val)).trans (Nat.card_fin 32)
    have hZ : Nat.card (center (OrderThirtyTwoRankModel j.val)) ≤ 4 := by
      rw [card_center_orderThirtyTwoRankModel]
      exact j.property.1
    have h₂ : 2 ≤ Group.rank (OrderThirtyTwoRankModel j.val) := by
      rw [orderThirtyTwoRankModel_rank]
      exact j.property.2.1
    have h₄ : Group.rank (OrderThirtyTwoRankModel j.val) ≤ 4 := by
      rw [orderThirtyTwoRankModel_rank]
      exact j.property.2.2
    have h := small_center_order32_kernel_classes_le hN hZ h₂ h₄
    rw [orderThirtyTwoRankModel_rank] at h
    exact h
  calc
    _ ≤ ∑ j : I, gWith (C j) 1024 := Higman.gWith_le_sum_of_order_cover C hcover
    _ ≤ ∑ j : I, budget j.val := Finset.sum_le_sum fun j _ => hbound j
    _ = ∑ j ∈ Finset.univ.filter eligible, budget j :=
      (Finset.sum_subtype (p := eligible) (Finset.univ.filter eligible)
        (fun _ => by simp) budget).symm
    _ = _ := eligible_budgets_sum

end Erdos1160

/--
info: 'Erdos1160.order1024_rank_five_nonabelian_small_center_frattini_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_five_nonabelian_small_center_frattini_le
