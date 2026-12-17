module

public import Erdos1160.OrderTwentyFourNormalThree
public import Erdos1160.OrderTwentyFourSylow
public import Erdos1160.NormalSylowTwoTwentyFour

/-!
# An upper bound at order twenty-four

Every group of order twenty-four has a normal Sylow subgroup or is the
symmetric group on four letters.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most thirty-three isomorphism classes of groups have order twenty-four. -/
theorem g_twenty_four_le_thirty_three : g 24 ≤ 33 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S := cls (FiniteGrp.of (Equiv.Perm (Fin 4)))
  let A := classesWith HasNormalThree 24
  let B := classesWith HasNormalSylowTwo 24
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 24} ⊆ A ∪ (B ∪ {S}) := by
    rintro _ ⟨G, hG, rfl⟩
    let P : Sylow 3 G := Classical.choice inferInstance
    by_cases hP : (P : Subgroup G).Normal
    · have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 8)
        (by simpa using hG) (by decide)).1
      exact Or.inl ⟨G, ⟨hG, P, hP, by simpa using hcard⟩, rfl⟩
    · rcases order_twenty_four_of_nonnormal_three hG P hP with ⟨H, hH, hcard⟩ | h
      · have hpow : Nat.card H = 2 ^ (Nat.card G).factorization 2 := by
          rw [hG, hcard]
          decide +kernel
        exact Or.inr (Or.inl ⟨G, ⟨hG, Sylow.ofCard H hpow, hH⟩, rfl⟩)
      · exact Or.inr (Or.inr ((cls_eq_iff G _).2 h))
  have hA : A.ncard ≤ 22 := normal_three_twenty_four_classes_le
  have hB : B.ncard ≤ 10 := normal_sylow_two_twentyfour_classes_le.trans
    (Nat.mul_le_mul_left 2 g_eight_le_five)
  have hfin : (A ∪ (B ∪ {S})).Finite :=
    (classesWith_finite HasNormalThree 24).union ((classesWith_finite HasNormalSylowTwo 24).union (Set.finite_singleton S))
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 24}).ncard ≤ 33
  calc
    _ ≤ (A ∪ (B ∪ {S})).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + (B ∪ {S}).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + 1) := by
      simpa only [Set.ncard_singleton] using Nat.add_le_add_left (Set.ncard_union_le B {S}) A.ncard
    _ ≤ 33 := by omega

/-- info: 'Erdos1160.g_twenty_four_le_thirty_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_twenty_four_le_thirty_three

end Erdos1160
