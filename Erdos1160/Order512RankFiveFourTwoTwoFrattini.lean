module

public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.RankFiveFourTwoTwoActionSplit
public import Erdos1160.RankFiveFourTwoTwoFrattiniCount
public import Erdos1160.RankFiveFourTwoTwoProjectedActionCover
public import Erdos1160.RankFiveFourTwoTwoTrivialProjection
import Erdos1160.FrattiniSylowThree

/-!
# Rank-five groups with mixed noncentral Frattini subgroup of order sixteen
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The full noncentral (C_4	imes C_2^2) Frattini branch at order 512
and generator rank five. -/
theorem order512_rank_five_four_two_two_noncentral_frattini_le :
    gWith RankFiveFourTwoTwoNoncentralFrattini 512 ≤ 672430817280 := by
  refine gWith_rank_five_four_two_two_frattini_le_of_action_cover
    (I := Fin 80) _ (by rw [Nat.card_fin])
    (fun j i => mixedNormalizedAut (mixedProjectedActionRow j i))
    mixed_projected_action_chart_read ?_
  intro P hP h
  obtain ⟨S, hΦ, hne, ht | hp⟩ := rankFiveFourTwoTwo_extension_cover P hP h
  · rcases rankFiveFourTwoTwo_top_chart_cover P S hΦ ht hne with hi | ht'
    · exact Or.inl hi
    · exact Or.inr (Or.inl ht')
  · have hp' : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
    obtain ⟨j, hj⟩ := exists_four_two_two_projected_chart_of_extension P hp' S hΦ hp
    exact Or.inr (Or.inr ⟨j, hj⟩)

/-- The mixed noncentral rank-five branch in the normal Sylow-two count
at order 1536. -/
theorem normal_sylow_two_order1536_rank_five_four_two_two_noncentral_frattini_le :
    gWith (HasNormalSylowTwoKernel RankFiveFourTwoTwoNoncentralFrattini) 1536 ≤ 3362154086400 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankFiveFourTwoTwoNoncentralFrattini
    9 5 (fun P hP hr => by
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_dvd_gl_three_part (IsPGroup.of_card hP) S
      have hpart : (3 : ℕ) ^ (Higman.glCard 5).factorization 3 = 9 := by
        rw [Higman.factorization_glCard_three]
        decide +kernel
      rw [hr.1, hpart] at hS
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_of_dvd (by decide) hS) 1)).trans_eq
        (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_five_four_two_two_noncentral_frattini_le)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_four_two_two_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_four_two_two_noncentral_frattini_le


/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_five_four_two_two_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_five_four_two_two_noncentral_frattini_le
