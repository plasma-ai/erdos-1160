module

public import Erdos1160.BinaryFourOuterSylowCount
public import Erdos1160.OuterSylowTwoPowerRankBound
public import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import all Erdos1160.QuaternionFrattiniImage
import Erdos1160.FrattiniQuotientStructure
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Small-center Frattini kernels at ambient rank four
-/

@[expose] public section

set_option autoImplicit false

open Subgroup Finset
open scoped commutatorElement

namespace Erdos1160

/-- Ambient rank four with a Frattini kernel whose center has order at most four. -/
def RankFourSmallCenterFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 4 ∧ Nat.card (center (frattini P)) ≤ 4

private def kernelRank (i : Fin 4) := i.val + 2
private def kernelCount : Fin 4 → ℕ := ![53, 137, 68, 7]
private def outerSylowCap : Fin 4 → ℕ := ![32, 256, 1024, 2048]
private def outerProfileCap : Fin 4 → ℕ := ![373, 308993, 60266977, 917907553]

private theorem small_center_kernel_sylow {N : Type} [Group N] [Finite N] (i : Fin 4)
    (hN : Nat.card N = 64) (hr : Group.rank N = kernelRank i) (hz : Nat.card (center N) ≤ 4)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)) :
    Nat.card S ≤ outerSylowCap i := by
  have h := card_mul_card_sylow_outer_two_power_le_by_rank (m := 6) hN S
  rw [hN, hr] at h
  have h' := h.trans (Nat.mul_le_mul_right _ hz)
  fin_cases i <;> change 64 * Nat.card S ≤ _ at h' <;> norm_num [outerSylowCap, kernelRank, Nat.choose] at h' ⊢ <;> omega

private theorem small_center_kernel_extensions {N : Type} [Group N] [Finite N] (i : Fin 4)
    (hN : Nat.card N = 64) (hr : Group.rank N = kernelRank i) (hz : Nat.card (center N) ≤ 4) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 4 → ZMod 2)))) 1024 ≤
      outerProfileCap i * 4 ^ 10 := by
  have hk : (∑ j : Fin 5, (∏ t : Fin j.val, (outerSylowCap i - 2 ^ t.val)) / Higman.glCard j.val) ≤
      outerProfileCap i := by fin_cases i <;> decide +kernel
  exact (binary_four_extensions_le_of_outer_sylow_card _ _ (small_center_kernel_sylow i hN hr hz) hk).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _))

private theorem rank_bounds_small_center_order_sixty_four {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 64) (hz : Nat.card (center N) ≤ 4) :
    2 ≤ Group.rank N ∧ Group.rank N ≤ 5 := by
  have hnc : ¬ IsMulCommutative N := by
    intro h
    rw [center_eq_top_iff.mpr h, Subgroup.card_top, hN] at hz
    contradiction
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 6) hN
  have hQ := card_frattini_quotient_two_pow_rank hp
  have hD := (frattini N).card_quotient_dvd_card
  rw [hQ, hN] at hD
  have hd : Group.rank N ≤ 6 := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hD
  constructor
  · by_contra! h
    let : IsCyclic N := isCyclic_of_rank_le_one (by omega)
    exact hnc IsCyclic.isMulCommutative
  · by_contra! h
    have hd₆ : Group.rank N = 6 := by omega
    have hΦcard := (frattini N).card_mul_index
    rw [(frattini N).index_eq_card, hQ, hd₆, hN] at hΦcard
    have hbot : frattini N = ⊥ := Subgroup.eq_bot_of_card_eq (frattini N) (by omega)
    apply hnc
    apply isMulCommutative_iff.mpr
    intro a b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hab : ⁅a, b⁆ ∈ exponentTwoLayer (⊤ : Subgroup N) :=
      mem_sup_left (commutator_mem_commutator (mem_top a) (mem_top b))
    rw [exponentTwoLayer_top_eq_frattini hp, hbot] at hab
    exact Subgroup.mem_bot.mp hab

private theorem rankFour_frattini_card {P : FiniteGrp.{0}} (hP : Nat.card P = 1024)
    (hr : Group.rank P = 4) : Nat.card (frattini P) = 64 := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  have h := (frattini P).card_mul_index
  rw [(frattini P).index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
  omega

private theorem small_center_kernel_rank_stratum_le (i : Fin 4) :
    gWith (fun P => RankFourSmallCenterFrattini P ∧ Group.rank (frattini P) = kernelRank i) 1024 ≤
      kernelCount i * (outerProfileCap i * 4 ^ 10) := by
  classical
  let pred (N : FiniteGrp.{0}) := Group.rank N = kernelRank i ∧ Nat.card (center N) ≤ 4
  let C := classesWith pred 64
  let : Finite C := (classesWith_finite pred 64).to_subtype
  let : Fintype C := Fintype.ofFinite C
  have hrep (c : C) : ∃ N : FiniteGrp.{0}, (Nat.card N = 64 ∧ pred N) ∧ cls N = c.val := c.property
  choose N hN hc using hrep
  let F (c : C) (P : FiniteGrp.{0}) := Nonempty (GroupExtension (N c) P (Multiplicative (Fin 4 → ZMod 2)))
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := fun P => RankFourSmallCenterFrattini P ∧ Group.rank (frattini P) = kernelRank i) (by
      rintro P hP ⟨⟨hr, hz⟩, hk⟩
      let K := FiniteGrp.of (frattini P)
      let c : C := ⟨cls K, K, ⟨rankFour_frattini_card hP hr, hk, hz⟩, rfl⟩
      obtain ⟨e⟩ := (cls_eq_iff (N c) K).mp (hc c)
      have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
      obtain ⟨q⟩ := frattini_binary_coordinates hp
      have u : P ⧸ frattini P ≃* Multiplicative (Fin 4 → ZMod 2) := hr ▸ q
      exact ⟨c, ⟨changeKernel e (extensionOfQuotient (frattini P) u)⟩⟩)
  have hcount : Fintype.card C ≤ kernelCount i := by
    rw [← Nat.card_eq_fintype_card]
    change gWith pred 64 ≤ kernelCount i
    refine (Higman.gWith_le_of_order_cover (Q := fun G => Group.rank G = kernelRank i)
      (fun _ _ H => H.1)).trans ?_
    have h := order_sixty_four_deduplicated_rank_bounds ⟨kernelRank i, by change i.val + 2 < 7; omega⟩
    fin_cases i <;> exact h
  calc
    _ ≤ ∑ c : C, gWith (F c) 1024 := h
    _ ≤ ∑ _c : C, outerProfileCap i * 4 ^ 10 :=
      sum_le_sum fun c _ => small_center_kernel_extensions i (hN c).1 (hN c).2.1 (hN c).2.2
    _ = Fintype.card C * (outerProfileCap i * 4 ^ 10) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- Count the four possible kernel ranks using 53, 137, 68 and 7 model classes. -/
theorem order1024_rankFourSmallCenterFrattini_le :
    gWith RankFourSmallCenterFrattini 1024 ≤ 11079106289467392 := by
  let F (i : Fin 4) (P : FiniteGrp.{0}) := RankFourSmallCenterFrattini P ∧
    Group.rank (frattini P) = kernelRank i
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankFourSmallCenterFrattini) (n := 1024) (by
    intro P hP h
    obtain ⟨hl, hu⟩ := rank_bounds_small_center_order_sixty_four (rankFour_frattini_card hP h.1) h.2
    let i : Fin 4 := ⟨Group.rank (frattini P) - 2, by omega⟩
    exact ⟨i, h, by change Group.rank (frattini P) = Group.rank (frattini P) - 2 + 2; omega⟩)
  exact (h.trans (sum_le_sum fun i _ => small_center_kernel_rank_stratum_le i)).trans_eq (by decide +kernel)

end Erdos1160
