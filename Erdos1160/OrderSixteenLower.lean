module

public import Erdos1160.Classes
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.GCD

/-!
# Seven groups of order sixteen

The exponent and the number of elements whose square is the identity distinguish
five abelian products and two groups with dihedral factors.
-/

@[expose] public section

namespace Erdos1160

private abbrev C (n : ℕ) := Multiplicative (ZMod n)

local instance (n : ℕ) [NeZero n] : Fintype (Multiplicative (ZMod n)) := inferInstanceAs (Fintype (ZMod n))

local instance (n : ℕ) : DecidableEq (Multiplicative (ZMod n)) := inferInstanceAs (DecidableEq (ZMod n))

private def orderSixteenGroups : Fin 7 → FiniteGrp.{0} :=
  ![FiniteGrp.of (C 16), FiniteGrp.of (C 8 × C 2), FiniteGrp.of (C 4 × C 4),
    FiniteGrp.of (C 4 × C 2 × C 2), FiniteGrp.of (C 2 × C 2 × C 2 × C 2),
    FiniteGrp.of (DihedralGroup 8), FiniteGrp.of (DihedralGroup 4 × C 2)]

private theorem card_C (n : ℕ) [NeZero n] : Fintype.card (C n) = n := ZMod.card n

private theorem orderSixteenGroups_card (i : Fin 7) : Nat.card (orderSixteenGroups i) = 16 := by
  fin_cases i <;>
    norm_num [orderSixteenGroups, FiniteGrp.of, Fintype.card_prod, card_C, DihedralGroup.card]

private noncomputable def squaresToOneCount (G : Type) [Group G] : ℕ := Nat.card {x : G // x * x = 1}

private theorem squaresToOneCount_eq_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) : squaresToOneCount G = squaresToOneCount H := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change x * x = 1 ↔ e x * e x = 1
  rw [← e.map_mul, ← e.map_one]
  exact e.injective.eq_iff.symm

private def orderSixteenInvariants : Fin 7 → ℕ × ℕ :=
  ![(16, 2), (8, 4), (4, 4), (4, 8), (2, 16), (8, 10), (4, 12)]

private theorem orderSixteenGroups_invariants (i : Fin 7) :
    (Monoid.exponent (orderSixteenGroups i), squaresToOneCount (orderSixteenGroups i)) =
      orderSixteenInvariants i := by
  fin_cases i
  case' «0» => change (Monoid.exponent (C 16), squaresToOneCount (C 16)) = (16, 2)
  case' «1» => change (Monoid.exponent (C 8 × C 2), squaresToOneCount (C 8 × C 2)) = (8, 4)
  case' «2» => change (Monoid.exponent (C 4 × C 4), squaresToOneCount (C 4 × C 4)) = (4, 4)
  case' «3» => change (Monoid.exponent (C 4 × C 2 × C 2), squaresToOneCount (C 4 × C 2 × C 2)) = (4, 8)
  case' «4» => change (Monoid.exponent (C 2 × C 2 × C 2 × C 2), squaresToOneCount (C 2 × C 2 × C 2 × C 2)) = (2, 16)
  case' «5» => change (Monoid.exponent (DihedralGroup 8), squaresToOneCount (DihedralGroup 8)) = (8, 10)
  case' «6» => change (Monoid.exponent (DihedralGroup 4 × C 2), squaresToOneCount (DihedralGroup 4 × C 2)) = (4, 12)
  all_goals
    apply Prod.ext
    · norm_num [Monoid.exponent_prod, ZMod.exponent, DihedralGroup.exponent, lcm_eq_nat_lcm]
    · rw [squaresToOneCount, Nat.card_eq_fintype_card]
      decide +kernel

private theorem orderSixteenInvariants_injective : Function.Injective orderSixteenInvariants := by
  decide +kernel

/-- There are at least seven isomorphism classes of groups of order sixteen. -/
theorem seven_le_g_sixteen : 7 ≤ g 16 := by
  let f (i : Fin 7) := cls (orderSixteenGroups i)
  have hf : Function.Injective f := by
    intro i j h
    obtain ⟨e⟩ := (cls_eq_iff (orderSixteenGroups i) (orderSixteenGroups j)).mp h
    apply orderSixteenInvariants_injective
    rw [← orderSixteenGroups_invariants, ← orderSixteenGroups_invariants]
    exact Prod.ext (Monoid.exponent_eq_of_mulEquiv e) (squaresToOneCount_eq_of_mulEquiv e)
  have hsub : Set.range f ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = 16} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨orderSixteenGroups i, orderSixteenGroups_card i, rfl⟩
  have hcard := Set.ncard_le_ncard hsub (classes_finite 16)
  rwa [Set.ncard_range_of_injective hf, Nat.card_fin] at hcard

end Erdos1160

/-- info: 'Erdos1160.seven_le_g_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.seven_le_g_sixteen
