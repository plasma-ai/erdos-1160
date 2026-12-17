module

public import Erdos1160.Order1536SpecificRankComparison
public import Erdos1160.Order512RankFiveAbelianFrattiniResidual
public import Erdos1160.RankFiveNonabelianBudget
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

/-- All noncentral rank-five Frattini kernels except for one abelian model
have an explicit combined count. -/
theorem order512_rank_five_noncentral_frattini_le_add_mixed_four_two_two :
    gWith (NoncentralFrattiniRank 5) 512 ≤ 2708044382208 +
      gWith (RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)))) 512 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveNonabelianFrattini, RankFiveAbelianNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512) (P := NoncentralFrattiniRank 5) (by
    rintro P _ ⟨hr, hn⟩
    by_cases hΦ : IsMulCommutative (frattini P)
    · exact ⟨1, hr, hΦ, hn⟩
    · exact ⟨0, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  exact (h.trans (Nat.add_le_add order512_rank_five_nonabelian_frattini_classes_le
    order512_rank_five_abelian_noncentral_frattini_le_add_mixed_four_two_two)).trans_eq (by omega)

/-- The rank-five allowance follows from a class bound for the mixed
abelian Frattini group of order sixteen. -/
theorem order512_rank_five_noncentral_frattini_le_of_mixed_four_two_two
    (h : gWith (RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)))) 512
      ≤ 2 ^ 40) :
    gWith (NoncentralFrattiniRank 5) 512 ≤ 2 ^ 42 :=
  (order512_rank_five_noncentral_frattini_le_add_mixed_four_two_two.trans
    (Nat.add_le_add_left h _)).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_noncentral_frattini_le_of_mixed_four_two_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_noncentral_frattini_le_of_mixed_four_two_two
