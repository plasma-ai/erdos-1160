module

public import Erdos1160.Order1536RankSixCyclicFrattiniActionRange
public import Erdos1160.Order1536RankSixElementaryDoubleAction
public import Erdos1160.Order1536RankSixPartial
public import Erdos1160.RankSixElementaryFrattiniActionRange
import all Erdos1160.OrderEight
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Rank-six kernels with cyclic, noncentral Frattini subgroup of order eight. -/
def RankSixCyclicNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* CyclicKernelEight) ∧ ¬ frattini P ≤ center P

/-- The remaining rank-six noncentral Frattini kernels after the cyclic order-eight
count and the elementary counts with action images of orders two and four. -/
def RankSixResidualFrattini (P : FiniteGrp.{0}) : Prop :=
  RankSixUncountedFrattini P ∧ ¬ RankSixCyclicNoncentralFrattini P ∧
    ¬ RankSixElementaryFrattiniIndexFour P

/-- The verified rank-six branches have a combined allowance of 718,958,231,552. -/
theorem normal_sylow_two_order1536_rank_six_le_of_residual_frattini :
    gWith (HasNormalSylowTwoKernel RankSixNoncentralFrattini) 1536 ≤
      718958231552 + gWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536 := by
  classical
  let A := classesWith (HasNormalSylowTwoKernel RankSixCyclicNoncentralFrattini) 1536
  let B := classesWith (HasNormalSylowTwoKernel RankSixElementaryFrattiniIndexFour) 1536
  let C := classesWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536
  have hcover : classesWith (HasNormalSylowTwoKernel RankSixUncountedFrattini) 1536 ⊆
      (A ∪ B) ∪ C := by
    rintro _ ⟨G, ⟨hG, P, hnormal, hP⟩, rfl⟩
    let Q := FiniteGrp.of P
    by_cases hcyclic : RankSixCyclicNoncentralFrattini Q
    · exact Or.inl (Or.inl ⟨G, ⟨hG, P, hnormal, hcyclic⟩, rfl⟩)
    · by_cases helem : RankSixElementaryFrattiniIndexFour Q
      · exact Or.inl (Or.inr ⟨G, ⟨hG, P, hnormal, helem⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, P, hnormal, hP, hcyclic, helem⟩, rfl⟩
  have hfinite : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  have hcount : gWith (HasNormalSylowTwoKernel RankSixUncountedFrattini) 1536 ≤
      29012000768 + gWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536 := by
    calc
      _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfinite
      _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
      _ ≤ _ := Nat.add_le_add_right
        (Nat.add_le_add normal_sylow_two_order1536_rank_six_cyclic_noncentral_frattini_le
          normal_sylow_two_order1536_rank_six_elementary_index_four_le) _
  exact normal_sylow_two_order1536_rank_six_le_of_uncounted_frattini.trans
    (Nat.add_le_add_left hcount _ |>.trans_eq (Nat.add_assoc _ _ _).symm)

/-- The sole rank-six residual kernel model is the product of the cyclic
groups of orders four and two. -/
theorem rank_six_residual_frattini_mixed_model (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (h : RankSixResidualFrattini P) :
    Nonempty ((frattini P) ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
  obtain ⟨⟨⟨hr, hn⟩, hab, htwo⟩, hcyclic, hfour⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  have hN : Nat.card (frattini P) = 8 := by
    have h := (frattini P).card_mul_index
    rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
    omega
  let : IsMulCommutative (frattini P) := hab
  rcases order_eight_abelian_models (frattini P) hN with hc | hm | he
  · exact (hcyclic ⟨hr, hc, hn⟩).elim
  · exact hm
  · rcases rank_six_elementary_frattini_indices P hP hr he hn with h₂ | h₄
    · exact (htwo ⟨hr, he, h₂⟩).elim
    · exact (hfour ⟨hr, he, h₄⟩).elim

/-- The unchecked rank-six part uses only the mixed abelian kernel
of order eight. -/
theorem normal_sylow_two_order1536_rank_six_residual_le_mixed_frattini :
    gWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536 ≤
      gWith (HasNormalSylowTwoKernel (fun P => Group.rank P = 6 ∧
        Nonempty ((frattini P) ≃* Multiplicative (ZMod 4 × ZMod 2)) ∧
        ¬ frattini P ≤ center P)) 1536 := by
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨P, hPn, h⟩
  have hP : Nat.card P = 512 := (sylow_two_order_and_index_of_card_three_mul P (a := 9) hG).1
  exact ⟨P, hPn, h.1.1.1, rank_six_residual_frattini_mixed_model _ hP h, h.1.1.2⟩

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_le_of_residual_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_le_of_residual_frattini

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_residual_le_mixed_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_residual_le_mixed_frattini
