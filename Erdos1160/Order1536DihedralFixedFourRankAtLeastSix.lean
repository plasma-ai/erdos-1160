module

public import Erdos1160.Order1536DihedralHighRankCount
public import Erdos1160.Order1536DihedralRankSixFixedFourCount
import Erdos1160.Order1536RankSixFixedFourCentralizer
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.FrattiniQuotientStructure

/-!
# Four rotation-fixed elements at ranks six through eight

At rank six the Frattini subgroup is elementary abelian and central.
The other ranks use the high-rank count with a bound on the fixed points.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- At rank six, four fixed elements give at most 5297075404800 dihedral extensions. -/
theorem gWith_order1536_dihedral_rank_six_four_fixed_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 4 E) 1536 ≤ 5297075404800 := by
  apply gWith_order1536_dihedral_rank_six_four_fixed_le_of_frattini
  · intro N a hN hr ha hfix
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp := IsPGroup.of_card (p := 2) (n := 8) hN
    have hS : closure (Set.range fun x : N => x ^ 2) ≤ frattini N := by
      rw [← exponentTwoLayer_top_eq_frattini hp, closure_le]
      rintro _ ⟨x, rfl⟩
      exact square_mem_exponentTwoLayer (mem_top x)
    refine ⟨hS.trans (order256_rank_six_frattini_central_of_four_fixed hN hr a ha hfix), ?_⟩
    intro x
    let y : frattini N := ⟨x.val, hS x.property⟩
    have hy := congrArg (fun z : frattini N => (z : N))
      (order256_rank_six_frattini_sq_eq_one_of_four_fixed hN hr a ha hfix y)
    exact Subtype.ext hy
  · intro N a hN hr ha hfix hpoint
    exact card_order256_rank_six_frattini_kernel_centralizer_le_one_of_four_fixed hN hr a ha hfix hpoint

/-- The dihedral family with four fixed elements and kernel rank at least six
has at most 5545066521600 classes. -/
theorem gWith_order1536_dihedral_four_fixed_rank_at_least_six_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 6 ≤ Group.rank N ∧
      HasExactFixedDihedralRotation N 4 E) 1536 ≤ 5545066521600 := by
  let Q (b : Bool) (E : FiniteGrp.{0}) :=
    if b then ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 7 ≤ Group.rank N ∧
      HasAtMostFixedDihedralRotation N 16 E
    else ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 4 E
  have hQ (b : Bool) : gWith (Q b) 1536 ≤ if b then 247991116800 else 5297075404800 := by
    cases b
    · exact gWith_order1536_dihedral_rank_six_four_fixed_le
    · exact gWith_order1536_dihedral_high_rank_le
  calc
    _ ≤ ∑ b, gWith (Q b) 1536 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hr, S, d, hF⟩
      rcases (show Group.rank N = 6 ∨ 7 ≤ Group.rank N by omega) with hr | hr
      · exact ⟨false, N, hN, hr, S, d, hF⟩
      · exact ⟨true, N, hN, hr, S, d, hF.trans_le (by decide)⟩
    _ ≤ ∑ b : Bool, if b then 247991116800 else 5297075404800 :=
      Finset.sum_le_sum fun b _ => hQ b
    _ ≤ 5545066521600 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_dihedral_rank_six_four_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_dihedral_rank_six_four_fixed_le

/-- info: 'Erdos1160.gWith_order1536_dihedral_four_fixed_rank_at_least_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_dihedral_four_fixed_rank_at_least_six_le
