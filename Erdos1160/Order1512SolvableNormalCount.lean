module

public import Erdos1160.Order1512SolvableNormal

import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.SmallChiefFactorExtensionCount

/-!
# Nonsolvable groups with nontrivial solvable radical at order 1512

Chief factors of order three or nine give quotient orders 504 or 168.
The irreducible extension counts bound the lifts of each quotient class.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_order1512_chief_three_le :
    gWith (HasElementaryChiefFactorWithQuotient (fun _ => True) 3 1 504) 1512 ≤
      188758080 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := gWith_elementary_chief_factor_with_quotient_le_of_bound (fun _ => True)
    3 1 504 216 (by decide) (fun Q hQ _ => by
      have hext := gWith_elementary_three_extension_le_of_irreducible_action Q
      have hcap : 2 ^ (504 : ℕ).factorization 2 * 3 ^ ((504 : ℕ).factorization 3 + 1).choose 2 =
          216 := by decide +kernel
      rw [hQ, hcap] at hext
      exact hext)
  have hg : gWith (fun _ => True) 504 = g 504 := by simp [gWith, g]
  rw [hg] at h
  exact h.trans (Nat.mul_le_mul_right 216 g_five_hundred_four_le_873880)

private theorem gWith_order1512_chief_nine_le :
    gWith (HasElementaryChiefFactorWithQuotient (fun _ => True) 3 2 168) 1512 ≤
      2116800 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := gWith_elementary_chief_factor_with_quotient_le (fun _ => True) 3 2 168 (by decide)
  have hg : gWith (fun _ => True) 168 = g 168 := by simp [gWith, g]
  have hcap : (168 : ℕ) * 3 ^ (2 * ((168 : ℕ).factorization 3 + 1).choose 2) = 1512 := by
    decide +kernel
  rw [hg, hcap] at h
  exact h.trans (Nat.mul_le_mul_right 1512 g_one_hundred_sixty_eight_le_1400)

/-- At most 190,874,880 nonsolvable isomorphism classes of order 1512 have
a nontrivial solvable normal subgroup. -/
theorem gWith_solvable_normal_witness_1512_le :
    gWith (fun G => ¬ Group.IsSolvable G ∧
      ∃ K : Subgroup G, K.Normal ∧ Group.IsSolvable K ∧ K ≠ ⊥) 1512 ≤ 190874880 := by
  let A := HasElementaryChiefFactorWithQuotient (fun _ => True) 3 1 504
  let B := HasElementaryChiefFactorWithQuotient (fun _ => True) 3 2 168
  have hcover : classesWith (fun G => ¬ Group.IsSolvable G ∧
      ∃ K : Subgroup G, K.Normal ∧ Group.IsSolvable K ∧ K ≠ ⊥) 1512 ⊆
      classesWith A 1512 ∪ classesWith B 1512 := by
    rintro _ ⟨G, ⟨hG, hns, K, hnormal, hsolvable, hK⟩, rfl⟩
    let : K.Normal := hnormal
    let : Group.IsSolvable K := hsolvable
    rcases order1512_solvable_normal_chief_factor_cases G hG hns K hK with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (classesWith A 1512 ∪ classesWith B 1512).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith A 1512 + gWith B 1512 := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_order1512_chief_three_le gWith_order1512_chief_nine_le

end Erdos1160

/--
info: 'Erdos1160.gWith_solvable_normal_witness_1512_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_normal_witness_1512_le
