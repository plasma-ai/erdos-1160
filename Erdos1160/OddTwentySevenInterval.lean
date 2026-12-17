module

public import Erdos1160.OddPartInterval
public import Erdos1160.OddTwentySevenSubgroups
import Erdos1160.Order6912Structure
import Erdos1160.TernaryPlaneMixedCore
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanClassTwoEffective
import Erdos1160.SylowCore

/-! # Comparison for odd part twenty-seven -/

@[expose] public section

namespace Erdos1160.CubeInterval

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

private theorem cover {a : ℕ} (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * 27) :
    HasNormalTernarySubgroup G ∨ NormalCore G ∨
    OddPartTwentySevenIntermediate (a - 3) G ∨ HasOrder27648AffineQuotient G := by
  by_cases ho : HasNormalTernarySubgroup G
  · exact Or.inl ho
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) hG
  let P : Sylow 2 G := default
  let : P.normalCore.Characteristic := sylow_normalCore_characteristic P
  obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hG (by decide : ¬ 2 ∣ 27)
  let S : Sylow 3 (G ⧸ P.normalCore) := default
  by_cases hs : S.toSubgroup.Normal
  · exact Or.inr (Or.inl ⟨ho, P, S, hs⟩)
  have hf (N : Subgroup (G ⧸ P.normalCore)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hn
    exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
  apply Or.inr ∘ Or.inr
  rcases (solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases S hQ hf hs).1 with rfl | rfl
  · have hK : Nat.card P.normalCore = 2 ^ (a - 3) := by
      have hprod := P.normalCore.card_mul_index
      rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hprod
      have hpow := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 27) hprod
      rw [← Nat.sub_add_cancel hb, pow_add] at hpow
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 3) hpow
    exact Or.inl (oddPartTwentySevenIntermediate_of_quotient P.normalCore hK
      (MulEquiv.refl _) hQ hf S hs)
  · obtain ⟨e⟩ := order27648_affine_quotient S hQ hf hs
    exact Or.inr ⟨e.toMonoidHom.comp (QuotientGroup.mk' P.normalCore),
      e.surjective.comp (QuotientGroup.mk'_surjective _)⟩

theorem strict {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) : g (2 ^ a * 27) < g (2 ^ (a + 5)) := by
  let F : Fin 4 → FiniteGrp.{0} → Prop :=
    ![HasNormalTernarySubgroup, NormalCore, OddPartTwentySevenIntermediate (a - 3),
      HasOrder27648AffineQuotient]
  have h := Higman.gWith_le_sum_of_order_cover F (P := fun _ => True) (n := 2 ^ a * 27) (by
    intro G hG _
    rcases cover G hG with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩)
  have hg : g (2 ^ a * 27) = gWith (fun _ => True) (2 ^ a * 27) := by simp [g, gWith]
  rw [hg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  refine lt_of_le_of_lt (h.trans (Nat.add_le_add (ternary_le ha ha')
    (Nat.add_le_add (normal_le ha ha') (Nat.add_le_add (intermediate_le ha ha')
      (affine_le ha ha'))))) (lt_of_lt_of_le ?_ (Higman.higmanLowerBoundEval_le _))
  interval_cases a <;> decide +kernel

theorem interval {a m : ℕ} (ha : a ≤ 13) (hm : 16 ≤ m) (hn : 2 ^ a * 27 ≤ 2 ^ m) :
    g (2 ^ a * 27) < g (2 ^ m) :=
  strict_of_odd_part_bounds (b := 4) (lo := 11) (by decide) (by decide) ha hm hn
    (fun _ h h' => strict h h')

end Erdos1160.CubeInterval

/-- info: 'Erdos1160.CubeInterval.interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CubeInterval.interval
