module

public import Erdos1160.Order5616Focal
public import Erdos1160.Order5616MarkedCount
import Erdos1160.IndexPrimeTwoGeneratorCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # A classification-free bound for the nonabelian simple groups of order 5616 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5616

theorem small_index_of_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hns : ¬ Group.IsSolvable G) : SmallIndex G := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  obtain ⟨hp, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 208) hG (by decide)
  have hn : N.index = Nat.card (Sylow 3 G) := P.card_eq_index_normalizer.symm
  by_cases hr : Nat.card (Sylow 3 G) ≤ 26
  · have hproper : N ≠ ⊤ := by
      intro h
      let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp h
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
      · rw [h, card_bot] at hp; contradiction
      · rw [h, card_top, hG] at hp; contradiction
    exact ⟨N, hproper, hn.trans_le hr⟩
  have test : ∀ d ∈ (208 : ℕ).divisors, 26 < d → d ≡ 1 [MOD 3] → d = 52 ∨ d = 208 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by decide⟩)
      (Nat.lt_of_not_ge hr) (card_sylow_modEq_one 3 G) with h | h
  · exact subgroup_index_le_twenty_six_of_fifty_two hG h
  · exact small_index_of_two_hundred_eight hG hns h

end Erdos1160.Order5616

namespace Erdos1160

open Order5616 in
theorem gWith_order5616_nonabelian_simple_le :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 5616 ≤ 390145172402821632 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![HasCycleAction 26 1, HasCycleAction 26 2]
  have h := Higman.gWith_le_sum_of_order_cover (P := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) F
    (n := 5616) (by
      rintro G hG ⟨hs, hn⟩
      let : IsSimpleGroup G := hs
      have hns : ¬ Group.IsSolvable G := fun h => hn ⟨⟨(IsSimpleGroup.comm_iff_isSolvable (G := G)).mpr h⟩⟩
      obtain ⟨H, hH, hi⟩ := small_index_of_simple hG hns
      obtain ⟨f, hf⟩ := exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H hH rfl)
      rcases actions_of_twenty_six G hG hns f hf with hc | hc
      · exact ⟨0, hc⟩
      · exact ⟨1, hc⟩)
  rw [Fin.sum_univ_two] at h
  have h1 := cycle_action_count (d := 26) (k := 1) (by decide) (by decide)
  have h2 := cycle_action_count (d := 26) (k := 2) (by decide) (by decide)
  exact h.trans ((Nat.add_le_add h1 h2).trans_eq (by decide +kernel))

end Erdos1160
