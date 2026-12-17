module

public import Erdos1160.Order10752Count
public import Erdos1160.TwentyOneActionCoverNine
import Erdos1160.Order1024ClassBound
import all Erdos1160.Order3584Count
public import Erdos1160.OddTwentyOneSolvableTowerCount
import all Erdos1160.Order1152MixedCoreCounts
import all Erdos1160.Order5376Count
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order256RankBudget
import Erdos1160.OrderEightyFour
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSixtyFourCount
import all Erdos1160.PointwiseSixArithmetic

@[expose] public section

open Finset

namespace Erdos1160

private def HasNormalHallTwentyOneToNine (Q : FiniteGrp.{0}) : Prop :=
  ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 21

/-- Solvable Hall towers with an order-21 normal Hall subgroup in the quotient.
The normalized Hall action uses the Sylow bounds for kernels of order at most 512. -/
theorem oddTwentyOneTower_count_le_nine (r b : ℕ) (hr : r ≤ 9) :
    gWith (OddTwentyOneSolvableCoreTower r b) (2 ^ r * (2 ^ b * 21)) ≤
      g (2 ^ b * 21) * (g (2 ^ r) * (((if r ≤ 8 then 49 else 343) * (7 * 243)) *
        (2 ^ r.choose 2) ^ b * (2 ^ r) ^ (b + 1).choose 2)) := by
  classical
  apply (Higman.gWith_le_of_order_cover (Q := fun E => ∃ Q : FiniteGrp.{0},
    Nat.card Q = 2 ^ b * 21 ∧ HasNormalHallTwentyOneToNine Q ∧ ExtensionOfKernelOrder (2 ^ r) Q E)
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
        (IsPGroup.of_card hTcard) hTcard (B := (if r ≤ 8 then 49 else 343) * (7 * 243))
        (exists_twenty_one_action_range_predicate_to_nine hN hr hH)
      rw [Nat.card_congr e.symm.toEquiv, hN, hQ] at h
      apply (Higman.gWith_le_of_order_cover (Q := fun E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
        (fun E _ hS => hS.elim fun S => ⟨changeQuotient e S⟩)).trans
      exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by positivity) hJb)))

/-- The three possible core quotients have orders 21, 42 and 84. -/
theorem gWith_order21504_solvable_le :
    gWith (fun G => Group.IsSolvable G) 21504 ≤ 5349577540670127035253687590742193602560 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![OddTwentyOneSolvableCoreTower 10 0, OddTwentyOneSolvableCoreTower 9 1,
      OddTwentyOneSolvableCoreTower 8 2]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun G => Group.IsSolvable G) F (n := 21504) (by
    intro G hG hs
    rcases oddTwentyOneSolvableCoreTower_cases (a := 10) hG hs with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.2⟩
    · exact ⟨2, h.2⟩)
  have h0 : gWith (F 0) 21504 ≤ 40564819207303340847894502572032 :=
    tower_zero_count_le (r := 10) order1024_classes_le_two_pow60 (by decide +kernel)
  have h1 : gWith (F 1) 21504 ≤ 69337675232714891877885094523830272 :=
    order1152_core_mul_le (oddTwentyOneTower_count_le_nine 9 1 (by decide))
      g_forty_two_le_twelve order512_le_two_pow48 (by decide +kernel)
  have h2 : gWith (F 2) 21504 ≤ 5349508162430075113058468857753167200256 :=
    order1152_core_mul_le (oddTwentyOneTower_count_le_nine 8 2 (by decide))
      g_eighty_four_le_twenty_seven order256_count_le_1966301197 (by decide +kernel)
  refine hcover.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact Nat.add_le_add h0 (Nat.add_le_add h1 h2)

end Erdos1160

/-- info: 'Erdos1160.gWith_order21504_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order21504_solvable_le
