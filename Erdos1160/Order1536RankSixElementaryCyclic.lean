module

public import Erdos1160.CharacteristicIndexTwoSylowThree
public import Erdos1160.NormalizedElementaryActiveExtension
public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.RankSixElementaryCyclicAction

/-!
# Rank-six elementary Frattini kernels with cyclic action

The index-two centralizer makes the Sylow three action faithful on a
five-dimensional binary space. Each kernel class therefore contributes at
most five split extension representatives.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private theorem elementaryKernelEight_card : Nat.card ElementaryKernelEight = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem elementaryKernelEight_square (q : ElementaryKernelEight) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- The order-512 kernel budget in the rank-six elementary cyclic family. -/
theorem order512_rank_six_elementary_cyclic_classes_le :
    gWith RankSixElementaryFrattiniIndexTwo 512 ≤ 2 ^ 37 := by
  apply rank_six_elementary_index_two_classes_le_of_chart_budget
  intro α hα2 hα
  exact gWith_normalized_elementary_single_active_six_lifts_le _ _
    elementaryKernelEight_card elementaryKernelEight_square α hα hα2
    rankSixBinaryQuotient_square (fun _ _ hchart => hchart)

/-- A rank-six elementary Frattini kernel with cyclic conjugation image contributes
at most five split extension representatives per kernel class. -/
theorem normal_sylow_two_order1536_rank_six_elementary_cyclic_le :
    gWith (HasNormalSylowTwoKernel RankSixElementaryFrattiniIndexTwo) 1536 ≤ 687194767360 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankSixElementaryFrattiniIndexTwo
    9 5 (fun P hP h => by
      let C := centralizer (frattini P : Set P)
      let : C.Characteristic := inferInstance
      have hΦ : frattini P ≤ C := by
        obtain ⟨u⟩ := h.2.1
        intro x hx
        apply mem_centralizer_iff.mpr
        intro y hy
        exact congrArg Subtype.val (u.injective (show
          u (⟨y, hy⟩ * ⟨x, hx⟩) = u (⟨x, hx⟩ * ⟨y, hy⟩) by
            rw [map_mul, map_mul, mul_comm]))
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_rank_six_le_nine_of_characteristic_index_two
        (IsPGroup.of_card hP) h.1 C h.2.2 hΦ S
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right hS 1)).trans_eq (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_six_elementary_cyclic_classes_le)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_elementary_cyclic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_elementary_cyclic_le
