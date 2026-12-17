module

public import Mathlib.GroupTheory.Perm.Centralizer

/-! # The oriented transposition counts for the degree-112 action -/

@[expose] public section

open Equiv

namespace Erdos1160.Order24864

/-- The block permutation and one bit on each of its transpositions. -/
abbrev MatchingCode (k : ℕ) :=
  {u : Perm (Fin 54) // u.cycleType = Multiset.replicate k 2} × (Fin k → Bool)

abbrev PairMoverCode := MatchingCode 27 ⊕ MatchingCode 26

set_option maxRecDepth 4096 in
theorem card_pairMoverCode : Nat.card PairMoverCode = 307399553889444303077449099743285215232000000 := by
  rw [Nat.card_sum]
  simp only [MatchingCode, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show Nat.card Bool = 2 by simp]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType,
    Fintype.card_fin]
  decide +kernel

end Erdos1160.Order24864
