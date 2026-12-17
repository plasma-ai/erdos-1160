module

public import Erdos1160.Order27648NormalCore
public import Erdos1160.Order27648Intermediate
public import Erdos1160.Order27648MarkedCount
import Erdos1160.Order6912Structure
import Erdos1160.TernaryPlaneMixedCore
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.GroupExtensionQuotientCount

@[expose] public section

namespace Erdos1160

private theorem order27648_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 27648) :
    HasNormalSylowTwo G ∨ HasNormalTernarySubgroup G ∨ Order27648NormalCore G ∨
    OddPartTwentySevenIntermediate 7 G ∨ HasOrder27648AffineQuotient G := by
  by_cases hn₂ : HasNormalSylowTwo G
  · exact Or.inl hn₂
  by_cases hodd : HasNormalTernarySubgroup G
  · exact Or.inr (Or.inl hodd)
  apply Or.inr ∘ Or.inr
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) (a := 10) hG
  let P : Sylow 2 G := default
  let : P.normalCore.Characteristic := sylow_normalCore_characteristic P
  obtain ⟨b, hb, _, hK, hQ⟩ := odd_part_twenty_seven_core_data (a := 10) P hG
    (fun h => hn₂ ⟨P,h⟩)
  have hR : 6 ≤ Group.rank P.normalCore := by
    by_contra! hl
    exact hodd (normal_ternary_subgroup_of_binary_core_rank_le_five G (a := 10) hG P (by omega))
  have hu := rank_le_of_card_two_pow P.normalCore hK
  let S : Sylow 3 (G ⧸ P.normalCore) := default
  by_cases hs : S.toSubgroup.Normal
  · let : S.toSubgroup.Normal := hs
    obtain ⟨hS, hc⟩ := odd_part_twenty_seven_core_normal_sylow_selfCentralizing (a := 10) P hG hQ S hs
    obtain ⟨i, he⟩ := (primeCubeQuotientCover 3 b (by decide)).covers hQ S.toSubgroup hS hc
    exact Or.inl ⟨b, ⟨hb, by omega⟩, FiniteGrp.of P.normalCore, hK, hR,
      FiniteGrp.of (G ⧸ P.normalCore), hQ, ⟨i,he⟩, hodd, ⟨extensionOfQuotient _ (MulEquiv.refl _)⟩⟩
  have hf (N : Subgroup (G ⧸ P.normalCore)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hn
    exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
  rcases (solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases S hQ hf hs).1 with rfl | rfl
  · exact Or.inr (Or.inl (oddPartTwentySevenIntermediate_of_quotient P.normalCore hK
      (MulEquiv.refl _) hQ hf S hs))
  · obtain ⟨e⟩ := order27648_affine_quotient S hQ hf hs
    exact Or.inr (Or.inr ⟨e.toMonoidHom.comp (QuotientGroup.mk' P.normalCore),
      e.surjective.comp (QuotientGroup.mk'_surjective _)⟩)

/-- The normal subgroups and the two exceptional binary-core quotients cover order 27648. -/
theorem order27648_count_le : g 27648 ≤ 63889115101491880115564769649534707957760 := by
  let F : Fin 5 → FiniteGrp.{0} → Prop :=
    ![HasNormalSylowTwo, HasNormalTernarySubgroup, Order27648NormalCore,
      OddPartTwentySevenIntermediate 7, HasOrder27648AffineQuotient]
  have h := Higman.gWith_le_sum_of_order_cover F (P := fun _ => True) (n := 27648) (by
    intro G hG _
    rcases order27648_cover G hG with h | h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩)
  have hg : g 27648 = gWith (fun _ => True) 27648 := by simp [g, gWith]
  rw [hg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order27648_normal_two_le (Nat.add_le_add order27648_normal_ternary_le
    (Nat.add_le_add order27648_normal_core_le (Nat.add_le_add order27648_intermediate_le
      order27648_affine_le)))).trans_eq (by decide +kernel))

theorem order27648_solvable_count_le : gWith (fun G => Group.IsSolvable G) 27648 ≤ 2 ^ 136 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans
    (order27648_count_le.trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order27648_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order27648_count_le

/-- info: 'Erdos1160.order27648_solvable_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order27648_solvable_count_le
