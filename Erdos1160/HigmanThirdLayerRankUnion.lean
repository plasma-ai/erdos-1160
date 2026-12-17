module

public import Erdos1160.HigmanThirdLayerJacobiCount

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- Ranks at least two for a commutator pairing of dimensions d and k. -/
abbrev ThirdLayerLargeRank (d k : ℕ) :=
  {r : Fin (d + 1) // 2 ≤ r.val ∧ r.val ≤ k}

/-- Groups admitting a Jacobi-constrained normalized chart of rank at least two. -/
def HasLargeRankJacobiChart (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ThirdLayerLargeRank d k, HasDiagonalJacobiChart d r.property.2 G

private theorem gWith_exists_le_sum {I : Type*} [Fintype I] (Q : I → FiniteGrp.{0} → Prop)
    (n : ℕ) : gWith (fun G => ∃ i, Q i G) n ≤ ∑ i, gWith (Q i) n := by
  classical
  let X := classesWith (fun G => ∃ i, Q i G) n
  let Y (i : I) := classesWith (Q i) n
  have hm (x : X) : ∃ i, x.val ∈ Y i := by
    obtain ⟨E, ⟨hcard, i, hi⟩, he⟩ := x.property
    exact ⟨i, E, ⟨hcard, hi⟩, he⟩
  let code (x : X) : Σ i : I, Y i := ⟨(hm x).choose, x.val, (hm x).choose_spec⟩
  have hc : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Σ i : I, Y i => p.2.val) h)
  let : ∀ i, Finite (Y i) := fun _ => classesWith_finite _ _
  exact (Nat.card_le_card_of_injective code hc).trans_eq Nat.card_sigma

/-- All normalized ranks at least two cost at most one factor of d + 1. -/
theorem gWith_largeRankJacobiChart_le (d k : ℕ) :
    gWith (HasLargeRankJacobiChart d k) (2 ^ ((k + 1) + d)) ≤
      (d + 1) * 2 ^ ((k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2) := by
  let I := ThirdLayerLargeRank d k
  let n := 2 ^ ((k + 1) + d)
  let B := 2 ^ ((k + 1) * (d * (d + 1) / 2) + k - (d - 2) ^ 2)
  classical
  have hI : Fintype.card I ≤ d + 1 := by
    exact (Fintype.card_le_of_injective (Subtype.val : I → Fin (d + 1))
      Subtype.val_injective).trans_eq (Fintype.card_fin (d + 1))
  calc
    _ ≤ ∑ i : I, gWith (HasDiagonalJacobiChart d i.property.2) n :=
      gWith_exists_le_sum _ n
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ =>
      gWith_diagonalJacobiChart_le i.property.1 (Nat.le_of_lt_succ i.val.isLt) i.property.2)
    _ = Fintype.card I * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_largeRankJacobiChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeRankJacobiChart_le
