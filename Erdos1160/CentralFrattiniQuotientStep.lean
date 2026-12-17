module

public import Erdos1160.CentralFrattiniInvolutions
public import Erdos1160.FrattiniQuotientStructure

/-!
# Quotienting by the central involutions in the Frattini subgroup
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- The central involutions in the Frattini subgroup lie in the
ambient subgroup of squares and commutators. -/
theorem centralFrattiniInvolutions_le_exponentTwoLayer (hG : IsPGroup 2 G) :
    centralFrattiniInvolutions G ≤ exponentTwoLayer (⊤ : Subgroup G) := by
  rw [exponentTwoLayer_top_eq_frattini hG]
  exact centralFrattiniInvolutions_le_frattini G

/-- If the Frattini subgroup is nontrivial, quotienting by its central
involutions decreases the order exponent and keeps the generator rank.
The Frattini subgroup of the quotient is the image of the original one. -/
theorem exists_centralFrattiniInvolutions_quotient_step (hG : IsPGroup 2 G) {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hΦ : frattini G ≠ ⊥) :
    let Z := centralFrattiniInvolutions G
    ∃ s : ℕ, 0 < s ∧ s ≤ n - Group.rank G ∧ Nat.card Z = 2 ^ s ∧
      Nat.card (G ⧸ Z) = 2 ^ (n - s) ∧ Group.rank (G ⧸ Z) = Group.rank G ∧
      (frattini G).map (QuotientGroup.mk' Z) = frattini (G ⧸ Z) := by
  let Z := centralFrattiniInvolutions G
  let q := QuotientGroup.mk' Z
  have hQ : IsPGroup 2 (G ⧸ Z) := hG.of_surjective q (QuotientGroup.mk'_surjective Z)
  obtain ⟨s, hs, hZ⟩ := exists_card_centralFrattiniInvolutions_eq_two_pow_pos hG hΦ
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have hprod := Z.card_eq_card_quotient_mul_card_subgroup
  rw [hcard, hk, hZ, ← pow_add] at hprod
  have hsum : n = k + s := Nat.pow_right_injective Nat.prime_two.one_lt hprod
  have hQcard : Nat.card (G ⧸ Z) = 2 ^ (n - s) := hk.trans (by congr 1; omega)
  have hrank : Group.rank (G ⧸ Z) = Group.rank G :=
    (rank_eq_rank_quotient_of_le_frattini Z (centralFrattiniInvolutions_le_frattini G)).symm
  have hdiv := (frattini (G ⧸ Z)).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hQ, hrank, hQcard] at hdiv
  have hr : Group.rank G ≤ n - s := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  exact ⟨s, hs, by omega, hZ, hQcard, hrank,
    map_frattini_of_surjective_isPGroup_two hG q (QuotientGroup.mk'_surjective Z)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_centralFrattiniInvolutions_quotient_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_centralFrattiniInvolutions_quotient_step
