module

public import Erdos1160.Order1536FixedFreeDihedralRankSix
public import Erdos1160.Order1536FixedFreeDihedralRanks
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The fixed-point-free dihedral branch at order 1536
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

/-- The fixed-point-free dihedral branch is covered by abelian kernels and
the two possible nonabelian generator ranks. -/
theorem gWith_order1536_fixed_free_dihedral_le_of_rank_four_bound
    (h4 : gWith (fun E => ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧ Group.rank K = 4 ∧
      ∃ ψ : DihedralGroup 3 →* MulAut K, (∀ k, ψ (.r 1) k = k → k = 1) ∧
        Nonempty (E ≃* K ⋊[ψ] DihedralGroup 3)) 1536 ≤ 2 ^ 41) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ HasExactFixedDihedralRotation N 1 E)
      1536 ≤ 9896335953166 := by
  let P₆ (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
    HasExactFixedDihedralRotation N 1 E
  let P₄ (E : FiniteGrp.{0}) := ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧ Group.rank K = 4 ∧
    ∃ ψ : DihedralGroup 3 →* MulAut K, (∀ k, ψ (.r 1) k = k → k = 1) ∧
      Nonempty (E ≃* K ⋊[ψ] DihedralGroup 3)
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![HasAbelianFixedFreeDihedralCore1536, P₄, P₆]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1536) (P := fun E =>
    ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ HasExactFixedDihedralRotation N 1 E) (by
      rintro E _ ⟨N, hN, S, d, hc⟩
      have hf (x : N) (hx : S.conjAct d.rotation x = x) : x = 1 := by
        let T := {y : N // S.conjAct d.rotation y = y}
        let : Subsingleton T := Finite.card_le_one_iff_subsingleton.mp hc.le
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : T) ⟨1, map_one _⟩)
      rcases order256_fixed_free_dihedral_core_rank_cases hN d hc with ha | h4 | h6
      · exact ⟨0, N, hN, ha, S, d, hf⟩
      · obtain ⟨s, hr, _⟩ := exists_dihedral_splitting_of_fixed_free_rotation d hf
        refine ⟨1, N, hN, h4, s.conjAct, ?_, ⟨s.semidirectProductMulEquiv.symm⟩⟩
        intro x hx
        apply hf x
        change S.conjAct (s (.r 1)) x = x at hx
        rwa [hr] at hx
      · exact ⟨2, N, hN, h6, S, d, hc⟩)
  rw [Fin.sum_univ_three] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add
    gWith_order1536_abelian_fixed_free_dihedral_le h4)
    gWith_order1536_rank_six_fixed_free_dihedral_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_fixed_free_dihedral_le_of_rank_four_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_fixed_free_dihedral_le_of_rank_four_bound
