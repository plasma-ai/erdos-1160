module

public import Erdos1160.TwentyOneSmallCoreExtensions
public import Erdos1160.OddTwentyOneSolvableTowerCount
import all Erdos1160.OddTwentyOneSolvableTowerCount
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order256RankBudget
import Erdos1160.OrderEightyFour
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSixtyFourCount
import all Erdos1160.Order1152MixedCoreCounts
import all Erdos1160.PointwiseSixArithmetic

/-! # Solvable groups of order 5376 -/

@[expose] public section

open Finset

namespace Erdos1160

private def HasNormalHallTwentyOne (Q : FiniteGrp.{0}) : Prop :=
  ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 21

/-- Solvable Hall towers with an order-21 normal Hall subgroup in the quotient.
The action count uses the small binary range when the kernel exponent is at most seven. -/
theorem oddTwentyOneTower_count_le (r b : ℕ) :
    gWith (OddTwentyOneSolvableCoreTower r b) (2 ^ r * (2 ^ b * 21)) ≤
      g (2 ^ b * 21) * (g (2 ^ r) * ((if r ≤ 7 then 27783 else 2 ^ (4 * r + 3)) *
        (2 ^ r.choose 2) ^ b * (2 ^ r) ^ (b + 1).choose 2)) := by
  classical
  apply (Higman.gWith_le_of_order_cover (Q := fun E => ∃ Q : FiniteGrp.{0},
    Nat.card Q = 2 ^ b * 21 ∧ HasNormalHallTwentyOne Q ∧ ExtensionOfKernelOrder (2 ^ r) Q E)
      (fun E _ h => by
        obtain ⟨K, hKchar, hK, hQ, hHall⟩ := h.coreLayer
        let : K.Characteristic := hKchar
        exact ⟨FiniteGrp.of (E ⧸ K), hQ, hHall, hK ▸
          extensionOfKernelOrder_of_quotient K (MulEquiv.refl (E ⧸ K))⟩)).trans
  apply gWith_extensionOfKernelOrder_by_quotient_le
  · rintro Q Q' e ⟨H, hHn, hH⟩
    exact ⟨H.map e.toMonoidHom, Subgroup.Normal.map hHn _ e.surjective,
      (Subgroup.card_map_of_injective e.injective).trans hH⟩
  · rintro Q hQ ⟨H, hHn, hH⟩
    let : H.Normal := hHn
    have hidx : H.index = 2 ^ b := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 21)
      have he := H.card_mul_index
      rwa [hH, hQ, mul_comm (2 ^ b)] at he
    have hcop : (Nat.card H).Coprime H.index := by
      rw [hH, hidx]
      exact (by decide : Nat.Coprime 21 2).pow_right b
    obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hTcard : Nat.card T = 2 ^ b := hT.symm.index_eq_card.symm.trans hidx
    let φ : T →* MulAut H :=
      H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
    let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hT).symm
    obtain ⟨J, hJcard, hJ⟩ := Group.rank_spec T
    let z : J → T := Subtype.val
    have hz : Subgroup.closure (Set.range z) = ⊤ := by simpa [z] using hJ
    have hJb : Nat.card J ≤ b := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hJcard]
      exact rank_le_of_card_two_pow T hTcard
    apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
    · rintro N N' E f ⟨S⟩
      exact ⟨changeKernel f S⟩
    · intro N hN
      have h := gWith_semidirect_twenty_one_kernel_le N H T J φ z hz hN hH
        (IsPGroup.of_card hTcard) hTcard (B := if r ≤ 7 then 27783 else 2 ^ (4 * r + 3)) (by
          split_ifs with hr
          · exact exists_small_twenty_one_action_range_predicate hN hr hH
          · exact exists_odd_twenty_one_action_range_predicate hN hH)
      rw [Nat.card_congr e.symm.toEquiv, hN, hQ] at h
      apply (Higman.gWith_le_of_order_cover (Q := fun E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
        (fun E _ hS => hS.elim fun S => ⟨changeQuotient e S⟩)).trans
      exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by positivity) hJb)))

private theorem tower_count_le {r b : ℕ} (hr : r ≤ 7) :
    gWith (OddTwentyOneSolvableCoreTower r b) (2 ^ r * (2 ^ b * 21)) ≤
      g (2 ^ b * 21) * (g (2 ^ r) * (27783 * (2 ^ r.choose 2) ^ b * (2 ^ r) ^ (b + 1).choose 2)) := by
  simpa only [ite_eq_left hr] using oddTwentyOneTower_count_le r b

private theorem tower_zero_count_le {r k bound : ℕ} (hK : g (2 ^ r) ≤ k)
    (hbound : k * 2 ^ (4 * r + 5) = bound) :
    gWith (OddTwentyOneSolvableCoreTower r 0) (2 ^ r * 21) ≤ bound := by
  exact (gWith_solvable_odd_twenty_one_tower_zero_le r).trans
    ((Nat.mul_le_mul_right _ hK).trans_eq hbound)

/-- The three possible core quotients have orders 21, 42 and 84. -/
theorem gWith_order5376_solvable_le :
    gWith (fun G => Group.IsSolvable G) 5376 ≤ 225788756684675691315200 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![OddTwentyOneSolvableCoreTower 8 0, OddTwentyOneSolvableCoreTower 7 1,
      OddTwentyOneSolvableCoreTower 6 2]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun G => Group.IsSolvable G) F (n := 5376) (by
    intro G hG hs
    rcases oddTwentyOneSolvableCoreTower_cases (a := 8) hG hs with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.2⟩
    · exact ⟨2, h.2⟩)
  have h0 : gWith (F 0) 5376 ≤ 270246378726420905984 :=
    tower_zero_count_le (r := 8) order256_count_le_1966301197 (by decide +kernel)
  have h1 : gWith (F 1) 5376 ≤ 14667206920910143488 :=
    order1152_core_mul_le (tower_count_le (r := 7) (b := 1) (by decide))
      g_forty_two_le_twelve g_one_hundred_twenty_eight_le (by decide +kernel)
  have h2 : gWith (F 2) 5376 ≤ 225503843099028360265728 :=
    order1152_core_mul_le (tower_count_le (r := 6) (b := 2) (by decide))
      g_eighty_four_le_twenty_seven g_sixty_four_le_1068 (by decide +kernel)
  refine hcover.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact Nat.add_le_add h0 (Nat.add_le_add h1 h2)

end Erdos1160

/-- info: 'Erdos1160.gWith_order5376_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order5376_solvable_le
