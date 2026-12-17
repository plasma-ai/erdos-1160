module

public import Erdos1160.Table255ElementarySquares
public import Erdos1160.Table255ProfileReduction

/-!
# The residual count at the last dyadic table row
-/

@[expose] public section

namespace Erdos1160

/-- The row-255 upper bound follows from the count of the profiles outside both
the elementary square family and the verified rank and third-layer allowance. -/
theorem twoGroupBound_255_of_remaining_rank_profiles
    (h : gWith (fun G => Table255Residual G ∧ ¬ Higman.HasCentralElementarySquares G) (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  let P (G : FiniteGrp.{0}) := Higman.HasCentralElementarySquares G
  let a : ℕ := 2 ^ 1199876
  let b : ℕ := 2 ^ 1204457
  have hab := Nat.pow_le_pow_right (n := 2) (i := 1199876) (j := 1204457)
    (by decide) (by decide)
  change a ≤ b at hab
  apply twoGroupBound_255_of_residual
  have hcover : classesWith Table255Residual (2 ^ 255) ⊆ classesWith P (2 ^ 255) ∪
      classesWith (fun G => Table255Residual G ∧ ¬ P G) (2 ^ 255) := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    by_cases hc : P G
    · exact Or.inl ⟨G, ⟨hG, hc⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hP, hc⟩, rfl⟩
  change gWith Table255Residual (2 ^ 255) ≤ b
  calc
    _ ≤ _ := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith P (2 ^ 255) + gWith (fun G => Table255Residual G ∧ ¬ P G) (2 ^ 255) :=
      Set.ncard_union_le _ _
    _ ≤ a + (b - a) := Nat.add_le_add Higman.central_elementary_square_count_255_le h
    _ = b := Nat.add_sub_of_le hab

end Erdos1160

/-- info: 'Erdos1160.twoGroupBound_255_of_remaining_rank_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_remaining_rank_profiles
