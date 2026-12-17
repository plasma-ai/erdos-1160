module

public import Erdos1160.Order512RankFiveAbelianFrattiniCover
public import Erdos1160.Order512RankFiveMixedSixteenFrattiniTight
public import Erdos1160.Order1536RankFiveElementaryFrattini
public import Erdos1160.Order1536RankFiveFourFourFrattiniFast

/-!
# The remaining rank-five abelian Frattini count

The cyclic, C8 × C2, C4 × C4 and elementary abelian models contribute
the explicit constant. The remaining term counts noncentral Frattini
kernels of type C4 × C2 × C2.
-/

@[expose] public section

namespace Erdos1160

/-- Four verified model counts leave only the C4 × C2 × C2 branch. -/
theorem order512_rank_five_abelian_noncentral_frattini_le_add_mixed_four_two_two :
    gWith RankFiveAbelianNoncentralFrattini 512 ≤ 2592079872000 +
      gWith (RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)))) 512 := by
  let R := gWith (RankFiveNoncentralFrattiniModel
    (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)))) 512
  have h := order512_rank_five_abelian_noncentral_frattini_le_of_model_counts (c := R)
    order512_rank_five_mixed_sixteen_noncentral_frattini_tight_le
    order512_rank_five_four_four_noncentral_frattini_le
    le_rfl order512_rank_five_elementary_noncentral_frattini_classes_le
  calc
    _ ≤ 2 ^ 27 + 2 ^ 40 + 1406534680576 + R + 85899345920 := h
    _ = (2 ^ 27 + 2 ^ 40 + 1406534680576 + 85899345920) + R := Nat.add_right_comm _ _ _
    _ = _ := by
      rw [show 2 ^ 27 + 2 ^ 40 + 1406534680576 + 85899345920 = 2592079872000 by
        decide +kernel]

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_abelian_noncentral_frattini_le_add_mixed_four_two_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_abelian_noncentral_frattini_le_add_mixed_four_two_two
