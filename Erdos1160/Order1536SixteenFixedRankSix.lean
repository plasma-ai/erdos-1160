module

public import Erdos1160.Order1536SixteenFixedCentralElementary
public import Erdos1160.Order1536SixteenFixedCentralCyclic
public import Erdos1160.Order1536SixteenFixedNoncentralRankSix
public import Erdos1160.Order1536DihedralHighRankCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFourAndSix

/-!
# All rank-six kernels in the sixteen-fixed order-1536 dihedral count

The Frattini group has order four. The cyclic model may be central or
noncentral, while the elementary model is always central.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

/-- All rank-six kernels with sixteen fixed elements give at most the sum
of the central elementary, central cyclic, and noncentral counts. -/
theorem gWith_order1536_sixteen_fixed_rank_six_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ 43780456734720 := by
  let A (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    (Group.rank N = 6 ∧ Higman.HasCentralElementarySquares N) ∧
    HasExactFixedDihedralRotation N 16 E
  let B (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    (Group.rank N = 6 ∧ frattini N ≤ center N ∧
      Nonempty (frattini N ≃* Multiplicative (ZMod 4))) ∧
    HasExactFixedDihedralRotation N 16 E
  let C (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
    (¬ frattini N ≤ center N) ∧ HasExactFixedDihedralRotation N 16 E
  let Q : Fin 3 → FiniteGrp.{0} → Prop := ![A, B, C]
  have hcover := Higman.gWith_le_sum_of_order_cover Q (n := 1536)
    (P := fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 16 E) (by
      rintro E _ ⟨N, hN, hr, hP⟩
      have hp := IsPGroup.of_card (p := 2) (n := 8) hN
      have hqc := card_frattini_quotient_two_pow_rank hp
      have hc := (frattini N).card_eq_card_quotient_mul_card_subgroup
      rw [hN, hqc, hr] at hc
      have hΦ : Nat.card (frattini N) = 4 := by omega
      rcases order_four_models (frattini N) hΦ with hu | ⟨⟨u⟩⟩
      · by_cases h : frattini N ≤ center N
        · exact ⟨1, N, hN, ⟨hr, h, hu⟩, hP⟩
        · exact ⟨2, N, hN, hr, h, hP⟩
      · have hsq (z : frattini N) : z ^ 2 = 1 := by
          apply u.injective
          rw [map_pow, map_one]
          exact (by decide : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1) (u z)
        have hcentral := frattini_le_center_of_elementary_card_four hp hΦ hsq
        have hS : closure (Set.range fun x : N => x ^ 2) ≤ frattini N := by
          rw [← exponentTwoLayer_top_eq_frattini hp, closure_le]
          rintro _ ⟨x, rfl⟩
          exact square_mem_exponentTwoLayer (mem_top x)
        have hElem : Higman.HasCentralElementarySquares N := by
          refine ⟨hS.trans hcentral, fun x => ?_⟩
          let z : frattini N := ⟨x.val, hS x.property⟩
          exact Subtype.ext (congrArg (fun z : frattini N => (z : N)) (hsq z))
        exact ⟨0, N, hN, ⟨hr, hElem⟩, hP⟩)
  refine hcover.trans ?_
  rw [Fin.sum_univ_three]
  exact Nat.add_le_add (Nat.add_le_add gWith_order1536_sixteen_fixed_central_elementary_rank_six_le
    gWith_order1536_sixteen_fixed_central_cyclic_rank_six_le)
    gWith_order1536_sixteen_fixed_noncentral_rank_six_le

/-- The previously checked bounds for ranks seven and eight complete the
sixteen-fixed count at rank at least six. -/
theorem gWith_order1536_sixteen_fixed_rank_at_least_six_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 6 ≤ Group.rank N ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ 44028447851520 := by
  let A (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
    HasExactFixedDihedralRotation N 16 E
  let B (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 7 ≤ Group.rank N ∧
    HasAtMostFixedDihedralRotation N 16 E
  let Q (b : Bool) (E : FiniteGrp.{0}) := if b then B E else A E
  have hQ (b : Bool) : gWith (Q b) 1536 ≤ if b then 247991116800 else 43780456734720 := by
    cases b
    · exact gWith_order1536_sixteen_fixed_rank_six_le
    · exact gWith_order1536_dihedral_high_rank_le
  calc
    _ ≤ ∑ b : Bool, gWith (Q b) 1536 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hr, S, d, hF⟩
      rcases (show Group.rank N = 6 ∨ 7 ≤ Group.rank N by omega) with hr | hr
      · exact ⟨false, N, hN, hr, S, d, hF⟩
      · exact ⟨true, N, hN, hr, S, d, hF.le⟩
    _ ≤ ∑ b : Bool, if b then 247991116800 else 43780456734720 :=
      Finset.sum_le_sum fun b _ => hQ b
    _ ≤ 44028447851520 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_rank_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_rank_six_le

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_rank_at_least_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_rank_at_least_six_le
