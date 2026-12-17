module

public import Erdos1160.HigmanSimsShallowJacobiChart

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-!
# Count shallow Jacobi groups over all profiles and scalar ranks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

abbrev IsShallowJacobiRank {k : ℕ} (P : SimsOuterProfile (3 * k) (2 * k) 5) (a : ℕ) :=
  (2 ≤ a ∧ P.coreSize ≤ (k - 3) + 1) ∨ (a = 1 ∧ 3 * P.coreSize ≤ 2 * k)

/-- The shallow profiles with a higher-rank action on a small core, or a
rank-one action on a core of size at most two thirds of k. -/
def HasSimsShallowJacobiProfile (k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : SimsOuterProfile (3 * k) (2 * k) 5) (W : P.Witness G) (a : ℕ),
    SimsShallowJacobiShape P ∧ W.HasScalarJacobiRank a ∧ a ≤ k - 3 ∧ IsShallowJacobiRank P a

/-- The scalar-rank and outer-profile choices fit the same Higman allowance
as the fixed-profile class count. -/
theorem gWith_simsShallowJacobiProfile_le_higman {k : ℕ} (hk : 512 ≤ k) :
    (gWith (HasSimsShallowJacobiProfile k) (2 ^ (3 * k)) : ℝ) ≤
      2 ^ (higmanExponent (3 * k + 1) - 3 * k) := by
  classical
  let I := {i : SimsOuterProfile (3 * k) (2 * k) 5 × Fin (k - 3 + 1) //
    SimsShallowJacobiShape i.1 ∧ IsShallowJacobiRank i.1 i.2.val}
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) (G : FiniteGrp.{0}) := ∃ W : i.val.1.Witness G, W.HasScalarJacobiRank i.val.2.val
  let B : ℝ := higmanExponent (3 * k + 1) - 3 * k - shallowJacobiOuterBits k - Nat.clog 2 (k - 3 + 1)
  have hcount (i : I) : (gWith (F i) (2 ^ (3 * k)) : ℝ) ≤ 2 ^ B :=
    i.property.1.gWith_jacobiRank_le hk (Nat.le_of_lt_succ i.val.2.isLt) i.property.2
  have hcard : Nat.card I ≤ 2 ^ (shallowJacobiOuterBits k + Nat.clog 2 (k - 3 + 1)) := by
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    rw [Nat.card_prod, Nat.card_fin, pow_add]
    exact Nat.mul_le_mul
      ((card_simsOuterProfile_le (by omega : 0 < 3 * k) (by decide : 3 ≤ 5)).trans
        (shallowJacobi_outer_factor_le (by omega)))
      (Nat.le_pow_clog (by decide : 1 < 2) (k - 3 + 1))
  have hcast : (Nat.card I : ℝ) ≤
      (2 : ℝ) ^ (↑(shallowJacobiOuterBits k + Nat.clog 2 (k - 3 + 1)) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hcard
  have hsum : gWith (HasSimsShallowJacobiProfile k) (2 ^ (3 * k)) ≤ ∑ i, gWith (F i) (2 ^ (3 * k)) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨P, W, a, hP, hW, ha, hcase⟩
    exact ⟨⟨(P, ⟨a, Nat.lt_succ_of_le ha⟩), hP, hcase⟩, W, hW⟩
  calc
    _ ≤ ∑ i, (gWith (F i) (2 ^ (3 * k)) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2 : ℝ) ^ B := Finset.sum_le_sum fun i _ => hcount i
    _ = (Nat.card I : ℝ) * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2 : ℝ) ^ (↑(shallowJacobiOuterBits k + Nat.clog 2 (k - 3 + 1)) : ℝ) * 2 ^ B :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      dsimp only [B]
      linarith

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsShallowJacobiProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsShallowJacobiProfile_le_higman
