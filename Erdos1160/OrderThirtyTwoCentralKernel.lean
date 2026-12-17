module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.FrattiniCoordinates

/-!
# Central kernels for the order-thirty-two extension count

A binary character kills some central involution. A group of rank at
least four admits a central involution whose quotient is elementary
abelian.
-/

@[expose] public section

namespace Erdos1160

/-- In a group of order thirty-two, a binary character kills a central subgroup of order two. -/
theorem exists_central_two_le_ker_of_card_thirty_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 32) (χ : G →* Multiplicative (ZMod 2)) :
    ∃ Z : Subgroup G, Nat.card Z = 2 ∧ Z ≤ Subgroup.center G ∧ Z ≤ χ.ker := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hrange : Nat.card χ.range ∣ 2 := by
    simpa only [htwo] using χ.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range χ
  have hker : 2 ∣ Nat.card χ.ker := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hrange with h | h <;> rw [h, hG] at hprod <;> omega
  exact exists_central_prime_le_normal (IsPGroup.of_card (show Nat.card G = 2 ^ 5 from hG)) χ.ker hker

private theorem order_thirty_two_sq_mem_frattini {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup 2 G) (x : G) : x ^ 2 ∈ frattini G := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  apply (QuotientGroup.eq_one_iff (N := frattini G) _).mp
  change QuotientGroup.mk' (frattini G) (x ^ 2) = 1
  apply e.injective
  rw [map_pow, map_pow, map_one]
  apply Multiplicative.toAdd.injective
  ext i
  change (2 : ℕ) • (e (QuotientGroup.mk' (frattini G) x)).toAdd i = 0
  rw [two_nsmul, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- A group of order thirty-two and generator rank at least four has a
central subgroup of order two that contains every square. -/
theorem exists_central_two_containing_squares_of_order_thirty_two_rank_ge_four
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 32) (hr : 4 ≤ Group.rank G) :
    ∃ Z : Subgroup G, Nat.card Z = 2 ∧ Z ≤ Subgroup.center G ∧ ∀ x : G, x ^ 2 ∈ Z := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card (show Nat.card G = 2 ^ 5 from hG)
  let F := frattini G
  have hquot : 16 ≤ Nat.card (G ⧸ F) := by
    rw [card_frattini_quotient_two_pow_rank hP]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hprod : Nat.card F * Nat.card (G ⧸ F) = 32 := by
    rw [← F.index_eq_card, F.card_mul_index, hG]
  have hFle : Nat.card F ≤ 2 := by
    have h := Nat.mul_le_mul_left (Nat.card F) hquot
    rw [hprod] at h
    omega
  have hchoose : ∃ Z : Subgroup G, Nat.card Z = 2 ∧ Z ≤ Subgroup.center G ∧ F ≤ Z := by
    by_cases hF : F = ⊥
    · have hdiv : 2 ∣ Nat.card (⊤ : Subgroup G) := by
        rw [Subgroup.card_top, hG]
        decide
      obtain ⟨Z, hZ, hZc, _⟩ := exists_central_prime_le_normal hP (⊤ : Subgroup G) hdiv
      exact ⟨Z, hZ, hZc, hF ▸ bot_le⟩
    · have hp : 0 < Nat.card F := Nat.card_pos
      have hne : Nat.card F ≠ 1 := fun h => hF (F.eq_bot_of_card_eq h)
      have hcard : Nat.card F = 2 := by omega
      obtain ⟨Z, hZ, hZc, hZF⟩ := exists_central_prime_le_normal hP F (by rw [hcard])
      have hZF' : Z = F := Subgroup.eq_of_le_of_card_ge hZF (hcard.trans hZ.symm).le
      exact ⟨Z, hZ, hZc, hZF' ▸ le_rfl⟩
  obtain ⟨Z, hZ, hZc, hFZ⟩ := hchoose
  exact ⟨Z, hZ, hZc, fun x => hFZ (order_thirty_two_sq_mem_frattini hP x)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_central_two_containing_squares_of_order_thirty_two_rank_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_central_two_containing_squares_of_order_thirty_two_rank_ge_four
