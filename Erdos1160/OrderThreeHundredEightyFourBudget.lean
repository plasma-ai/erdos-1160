module

public import Erdos1160.OrderOneHundredTwentyEightHighRank
public import Erdos1160.OrderThreeHundredEightyFourRankBudget
public import Erdos1160.OrderThreeHundredEightyFourSylow
public import Erdos1160.GroupExtensionKernelCount

import Mathlib.Tactic.FinCases

/-!
# The remaining group counts at order 384

The normal Sylow families are reduced to the four middle generator ranks
at order 128. The other classes are covered by the symmetric and dihedral
quotient families.
-/

@[expose] public section

open CategoryTheory Equiv Finset GroupExtension

namespace Erdos1160

private theorem order_one_hundred_twenty_eight_rank_zero_eq_zero :
    orderOneHundredTwentyEightRankCount 0 = 0 := by
  have hset : {P : FiniteGrp.{0} | Nat.card P = 128 ∧ Group.rank P = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro P hP
    have hsize : Nat.card P ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr (Group.rank_eq_zero_iff.mp hP.2)
    exact (by decide : ¬ 128 ≤ 1) (hP.1 ▸ hsize)
  rw [orderOneHundredTwentyEightRankCount, gWith, hset, Set.image_empty, Set.ncard_empty]

private theorem order_one_hundred_twenty_eight_rank_one_le_one :
    orderOneHundredTwentyEightRankCount 1 ≤ 1 := by
  let K := FiniteGrp.of (Multiplicative (ZMod 128))
  let : IsCyclic K := inferInstanceAs (IsCyclic (Multiplicative (ZMod 128)))
  have hK : Nat.card K = 128 := by
    change Nat.card (Multiplicative (ZMod 128)) = 128
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcover : classesWith (fun P => Group.rank P = 1) 128 ⊆ {cls K} := by
    rintro _ ⟨P, ⟨hP, hrank⟩, rfl⟩
    obtain ⟨s, hs, hgen⟩ := Group.rank_spec P
    rw [hrank] at hs
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    let : IsCyclic P := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨x, by simpa only [Subgroup.zpowers_eq_closure, Finset.coe_singleton] using hgen⟩
    exact Set.mem_singleton_iff.mpr
      ((cls_eq_iff P K).mpr ⟨mulEquivOfCyclicCardEq (hP.trans hK.symm)⟩)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The order-128 extreme ranks contribute at most 26794 classes to the normal Sylow count. -/
theorem normal_sylow_three_hundred_eighty_four_classes_le_of_middle_ranks
    {A₂ A₃ A₄ A₅ : ℕ}
    (h₂ : orderOneHundredTwentyEightRankCount 2 ≤ A₂)
    (h₃ : orderOneHundredTwentyEightRankCount 3 ≤ A₃)
    (h₄ : orderOneHundredTwentyEightRankCount 4 ≤ A₄)
    (h₅ : orderOneHundredTwentyEightRankCount 5 ≤ A₅) :
    gWith HasNormalThree 384 + gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384 ≤
      26794 + 5 * A₂ + 9 * A₃ + 20 * A₄ + 36 * A₅ := by
  let caps : Fin 8 → ℕ := ![0, 1, A₂, A₃, A₄, A₅, 256, 1]
  let weights : Fin 8 → ℕ := ![1, 2, 5, 9, 20, 36, 104, 168]
  have hcaps (d : Fin 8) : orderOneHundredTwentyEightRankCount d ≤ caps d := by
    fin_cases d
    · exact order_one_hundred_twenty_eight_rank_zero_eq_zero.le
    · exact order_one_hundred_twenty_eight_rank_one_le_one
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact g_one_hundred_twenty_eight_rank_six_le
    · exact g_one_hundred_twenty_eight_rank_seven_le_one
  calc
    _ ≤ ∑ d : Fin 8, weights d * orderOneHundredTwentyEightRankCount d :=
      normal_sylow_three_hundred_eighty_four_classes_le
    _ ≤ ∑ d : Fin 8, weights d * caps d := sum_le_sum fun d _ => Nat.mul_le_mul_left _ (hcaps d)
    _ = _ := by simp [weights, caps, Fin.sum_univ_succ]; ring

/-- The order-384 dihedral family whose lifted rotation fixes at most four kernel elements. -/
abbrev HasOrder384SmallFixedRotation (G : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 64 ∧
    ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      Nat.card {x : K // S.conjAct d.rotation x = x} ≤ 4

/-- Bound the classes with both Sylow subgroups nonnormal by the two quotient families. -/
theorem mixed_sylow_three_hundred_eighty_four_classes_le {A B : ℕ}
    (hS : gWith (ExtensionOfKernelOrder 16 (Perm (Fin 4))) 384 ≤ A)
    (hD : gWith HasOrder384SmallFixedRotation 384 ≤ B) :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384 ≤ A + B := by
  let S := classesWith (ExtensionOfKernelOrder 16 (Perm (Fin 4))) 384
  let D := classesWith HasOrder384SmallFixedRotation 384
  have hcover : classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384 ⊆ S ∪ D := by
    rintro _ ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
    rcases order_three_hundred_eighty_four_mixed_core_cases G hG htwo hthree with ⟨f, hf, hk⟩ | hfix
    · have he := extensionOfKernelOrder_of_quotient f.ker
        (QuotientGroup.quotientKerEquivOfSurjective f hf)
      rw [hk] at he
      exact Or.inl ⟨G, ⟨hG, he⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hfix⟩, rfl⟩
  calc
    _ ≤ (S ∪ D).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ S.ncard + D.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hS hD

/-- Four middle rank counts and the two quotient family counts suffice at order 384. -/
theorem g_three_hundred_eighty_four_le_of_counts {A₂ A₃ A₄ A₅ S D : ℕ}
    (h₂ : orderOneHundredTwentyEightRankCount 2 ≤ A₂)
    (h₃ : orderOneHundredTwentyEightRankCount 3 ≤ A₃)
    (h₄ : orderOneHundredTwentyEightRankCount 4 ≤ A₄)
    (h₅ : orderOneHundredTwentyEightRankCount 5 ≤ A₅)
    (hS : gWith (ExtensionOfKernelOrder 16 (Perm (Fin 4))) 384 ≤ S)
    (hD : gWith HasOrder384SmallFixedRotation 384 ≤ D)
    (hcap : 5 * A₂ + 9 * A₃ + 20 * A₄ + 36 * A₅ + S + D ≤ 5689637) :
    g 384 ≤ 5716431 := by
  let X := classesWith HasNormalThree 384
  let Y := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384
  let Z := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 384} ⊆ (X ∪ Y) ∪ Z := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
    · by_cases htwo : HasNormalSylowTwo G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
  have hfin : ((X ∪ Y) ∪ Z).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    g 384 ≤ ((X ∪ Y) ∪ Z).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ X.ncard + Y.ncard + Z.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ (26794 + 5 * A₂ + 9 * A₃ + 20 * A₄ + 36 * A₅) + (S + D) :=
      Nat.add_le_add (normal_sylow_three_hundred_eighty_four_classes_le_of_middle_ranks h₂ h₃ h₄ h₅)
        (mixed_sylow_three_hundred_eighty_four_classes_le hS hD)
    _ ≤ _ := by omega

/-- info: 'Erdos1160.g_three_hundred_eighty_four_le_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_eighty_four_le_of_counts

end Erdos1160
