module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount

/-!
# Partition the odd-part-three family by the normal Sylow subgroups
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private theorem nonnormal_three_classes_le_normal_two_add_neither (n : ℕ) :
    gWith (fun G => ¬ HasNormalPrime 3 G) n ≤
      gWith HasNormalSylowTwo n +
        gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n := by
  have hcover : classesWith (fun G => ¬ HasNormalPrime 3 G) n ⊆
      classesWith HasNormalSylowTwo n ∪
        classesWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n := by
    rintro _ ⟨G, ⟨hG, hn3⟩, rfl⟩
    by_cases hn2 : HasNormalSylowTwo G
    · exact Or.inl ⟨G, ⟨hG, hn2⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hn3, hn2⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
    (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)

/-- Groups without a normal Sylow three-subgroup are covered by the normal
Sylow two family and the family in which neither Sylow subgroup is normal. -/
theorem sum_nonnormal_three_classes_le_normal_two_add_neither (s : Finset ℕ) :
    (∑ n ∈ s, gWith (fun G => ¬ HasNormalPrime 3 G) n) ≤
      (∑ n ∈ s, gWith HasNormalSylowTwo n) +
        ∑ n ∈ s, gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun n _ => nonnormal_three_classes_le_normal_two_add_neither n

/-- Each of the two families can use half the budget assigned to groups
without a normal Sylow three-subgroup. -/
theorem sixteen_mul_sum_nonnormal_three_le_of_split_and_neither (m : ℕ)
    (hsplit : 32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith HasNormalSylowTwo n) ≤
      g (2 ^ m))
    (hneither : 32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m)) :
    16 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith (fun G => ¬ HasNormalPrime 3 G) n) ≤
      g (2 ^ m) := by
  have h := sum_nonnormal_three_classes_le_normal_two_add_neither
    ((Ico 1 (2 ^ m)).filter (fun n => oddPart n = 3))
  omega

end Erdos1160

/-- info: 'Erdos1160.sixteen_mul_sum_nonnormal_three_le_of_split_and_neither' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sixteen_mul_sum_nonnormal_three_le_of_split_and_neither
