module

public import Erdos1160.BinaryHeavySimpleCensusTail
public import Erdos1160.ProjectiveLinearTwoBinaryFactor
public import Erdos1160.ProjectiveLinearTwoCensus

/-!
# The binary-heavy simple census after covering the projective linear family
-/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

private theorem outer_order_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (OuterAutomorphismGroup G) = Nat.card (OuterAutomorphismGroup H) := by
  let f := MulAut.congr e
  have h (g : G) : f (MulAut.conj g) = MulAut.conj (e g) := by
    ext x
    simp [f, MulAut.congr, MulAut.conj_apply]
  refine Nat.card_congr (QuotientGroup.congr (MulAut.conj (G := G)).range
    (MulAut.conj (G := H)).range f ?_).toEquiv
  apply le_antisymm
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨e g, (h g).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := e.surjective y
    exact ⟨MulAut.conj g, ⟨g, rfl⟩, h g⟩

theorem outer_bounds_of_projective_linear_two_type {G : FiniteGrp.{0}}
    (h : IsProjectiveLinearTwoType G) :
    Nat.card (OuterAutomorphismGroup G) ≤ Nat.card G ∧
    2 * ordProj[2] (Nat.card G) * ordProj[2] (Nat.card (OuterAutomorphismGroup G)) ≤
      oddPart (Nat.card G) ^ 2 := by
  obtain ⟨_, F, f, h4, _, ⟨e⟩⟩ := h
  let : Field F := f
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  rw [Nat.card_congr e.toEquiv, outer_order_congr e]
  exact projective_linear_two_outer_bounds F h4

/-- The field of five elements supplies the remaining degree-five
alternating component through its projective linear model. -/
theorem alternating_binary_factor_five :
    let A := alternatingGroup (Fin 5)
    2 * ordProj[2] (Nat.card A) * ordProj[2] (Nat.card (OuterAutomorphismGroup A)) ≤
      oddPart (Nat.card A) ^ 2 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hF : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  obtain ⟨e⟩ := projectiveLinearTwo_equiv_alternating_five (ZMod 5) (Or.inr hF)
  have h := projective_linear_two_binary_factor (ZMod 5) (by omega)
  rw [Nat.card_congr e.toEquiv, outer_order_congr e] at h
  exact h

/-- The global census and the two outer bounds on the other simple
types suffice for the original binary-heavy tail. -/
theorem mul_sum_binary_heavy_large_odd_le_of_non_psl_two_outer_bounds_at {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      ¬ IsProjectiveLinearTwoType H → Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4))
    (hFactor : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      ¬ IsProjectiveLinearTwoType H →
      2 * ordProj[2] (Nat.card H) * ordProj[2] (Nat.card (OuterAutomorphismGroup H)) ≤
        oddPart (Nat.card H) ^ 2) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2, g n) ≤
      g (2 ^ m) := by
  refine mul_sum_binary_heavy_large_odd_le_of_simple_type_bounds_at hpower hM hbudget ?_ hCensus ?_
  · intro H hs hn
    by_cases h : IsProjectiveLinearTwoType H
    · have hsize := (outer_bounds_of_projective_linear_two_type h).1
      exact hsize.trans (by simpa only [pow_one] using
        Nat.pow_le_pow_right (Nat.card_pos (α := H)) (by decide : 1 ≤ 2))
    · exact hOuter H hs hn h
  · intro H hs hn
    by_cases h : IsProjectiveLinearTwoType H
    · exact (outer_bounds_of_projective_linear_two_type h).2
    · exact hFactor H hs hn h

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_heavy_large_odd_le_of_non_psl_two_outer_bounds_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_heavy_large_odd_le_of_non_psl_two_outer_bounds_at
