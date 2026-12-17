module

public import Erdos1160.RankTwoGroup

/-!
# Binary coordinates for the Frattini quotient
-/

@[expose] public section

namespace Erdos1160

private theorem sq_mem_frattini_of_isPGroup_two {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (x : P) : x ^ 2 ∈ frattini P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent P := hP.isNilpotent
  rw [frattini, Order.radical, Subgroup.mem_iInf]
  intro H
  rw [Subgroup.mem_iInf]
  intro hH
  exact H.sq_mem_of_index_two (hP.isCoatom_iff_index_eq_prime.mp hH) x

/-- The Frattini quotient of a finite 2-group has one binary coordinate per
generator in a generating set of minimum size. -/
theorem frattini_binary_coordinates {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) :
    Nonempty ((P ⧸ frattini P) ≃* Multiplicative (Fin (Group.rank P) → ZMod 2)) := by
  obtain ⟨d, ⟨e⟩⟩ := Higman.finite_quotient_mulEquiv_binary_of_sq_mem (frattini P)
    (sq_mem_frattini_of_isPGroup_two hP)
  have hr : Group.rank P = d :=
    (rank_eq_rank_quotient_of_le_frattini (frattini P) le_rfl).trans
      ((Group.rank_congr e).trans (rank_binary_coordinates d))
  subst d
  exact ⟨e⟩

/-- The Frattini quotient of a finite 2-group of generator rank `d` has order `2^d`. -/
theorem card_frattini_quotient_two_pow_rank {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) : Nat.card (P ⧸ frattini P) = 2 ^ Group.rank P := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin (Group.rank P) → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

end Erdos1160

/-- info: 'Erdos1160.frattini_binary_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_binary_coordinates

/-- info: 'Erdos1160.card_frattini_quotient_two_pow_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_quotient_two_pow_rank
