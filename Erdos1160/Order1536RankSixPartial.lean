module

public import Erdos1160.Order1536RankSixElementaryCyclic
public import Erdos1160.Order1536RankSixNonabelianFrattini

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The rank-six noncentral Frattini family. -/
def RankSixNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ ¬ frattini P ≤ center P

/-- The rank-six kernels with abelian noncentral Frattini subgroup remaining
after the elementary cyclic-action count. -/
def RankSixUncountedFrattini (P : FiniteGrp.{0}) : Prop :=
  RankSixNoncentralFrattini P ∧ IsMulCommutative (frattini P) ∧ ¬ RankSixElementaryFrattiniIndexTwo P

/-- The known rank-six branches leave only the stated abelian Frattini kernels. -/
theorem normal_sylow_two_order1536_rank_six_le_of_uncounted_frattini :
    gWith (HasNormalSylowTwoKernel RankSixNoncentralFrattini) 1536 ≤
      689946230784 + gWith (HasNormalSylowTwoKernel RankSixUncountedFrattini) 1536 := by
  classical
  let A := classesWith (HasNormalSylowTwoKernel RankSixNonabelianFrattini) 1536
  let B := classesWith (HasNormalSylowTwoKernel RankSixElementaryFrattiniIndexTwo) 1536
  let C := classesWith (HasNormalSylowTwoKernel RankSixUncountedFrattini) 1536
  have hcover : classesWith (HasNormalSylowTwoKernel RankSixNoncentralFrattini) 1536 ⊆
      (A ∪ B) ∪ C := by
    rintro _ ⟨G, ⟨hG, P, hnormal, hP⟩, rfl⟩
    let Q := FiniteGrp.of P
    by_cases habel : IsMulCommutative (frattini Q)
    · by_cases hcyclic : RankSixElementaryFrattiniIndexTwo Q
      · exact Or.inl (Or.inr ⟨G, ⟨hG, P, hnormal, hcyclic⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, P, hnormal, hP, habel, hcyclic⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨G, ⟨hG, P, hnormal, hP.1, habel⟩, rfl⟩)
  have hfinite : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add_right
      (Nat.add_le_add normal_sylow_two_order_1536_rank_six_nonabelian_frattini_le
        normal_sylow_two_order1536_rank_six_elementary_cyclic_le) _

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_le_of_uncounted_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_le_of_uncounted_frattini
