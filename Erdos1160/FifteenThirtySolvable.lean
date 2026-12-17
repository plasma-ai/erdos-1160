module

public import Erdos1160.OrderThirty
public import Erdos1160.PrimeOddPartSolvable

/-!
# Solvability at orders fifteen and thirty

Both orders have a normal Sylow five subgroup. The quotient has order
three or six, so the small odd-prime solvability theorem applies.
-/

@[expose] public section

namespace Erdos1160

/-- Every group of order fifteen or thirty is solvable. -/
theorem isSolvable_of_card_fifteen_or_thirty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 15 ∨ Nat.card G = 30) : Group.IsSolvable G := by
  obtain ⟨P, hnormal, hP⟩ : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 :=
    hG.elim (fun h => exists_normal_prime_of_card_mul_of_lt Nat.prime_five
      (by decide : 0 < 3) (by decide) h) exists_normal_five_of_card_thirty
  let : P.Normal := hnormal
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Group.IsNilpotent P :=
    (IsPGroup.of_card (p := 5) (n := 1) hP).isNilpotent
  have hquot : Nat.card (G ⧸ P) = 3 ∨ Nat.card (G ⧸ P) = 6 := by
    rw [← P.index_eq_card, P.index_eq_card_div, hP]
    rcases hG with h | h <;> rw [h] <;> decide
  let : Group.IsSolvable (G ⧸ P) := hquot.elim
    (isSolvable_of_card_two_pow_mul_of_small_odd_prime (a := 0) (Or.inl rfl))
    (isSolvable_of_card_two_pow_mul_of_small_odd_prime (a := 1) (Or.inl rfl))
  exact Group.isSolvable_of_subgroup_quotient P

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_card_fifteen_or_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_card_fifteen_or_thirty
