module

public import Erdos1160.PowerMonotone
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.GCD

/-!
# Thirteen groups beyond the doubling image at order sixty-four

The groups listed here have the property that each central element whose
square is one is itself a square. A direct factor of order two violates this
property. Exponent, square-to-one count and center order distinguish the
listed groups from each other.
-/

@[expose] public section

namespace Erdos1160

private abbrev C (n : ℕ) := Multiplicative (ZMod n)

local instance sixtyFourFintypeMultiplicativeZMod (n : ℕ) [NeZero n] :
    Fintype (Multiplicative (ZMod n)) := inferInstanceAs (Fintype (ZMod n))

local instance sixtyFourDecidableEqMultiplicativeZMod (n : ℕ) :
    DecidableEq (Multiplicative (ZMod n)) := inferInstanceAs (DecidableEq (ZMod n))

private def CentralInvolutionsAreSquares (G : Type) [Group G] : Prop :=
  ∀ x : G, x ∈ Subgroup.center G → x * x = 1 → ∃ y : G, y * y = x

private theorem centralInvolutionsAreSquares_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (h : CentralInvolutionsAreSquares G) : CentralInvolutionsAreSquares H := by
  intro x hx hxx
  have hmem := ((Subgroup.centerCongr e.symm) ⟨x, hx⟩).property
  change e.symm x ∈ Subgroup.center G at hmem
  have hsq : e.symm x * e.symm x = 1 := by rw [← e.symm.map_mul, hxx, e.symm.map_one]
  obtain ⟨y, hy⟩ := h (e.symm x) hmem hsq
  exact ⟨e y, by simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg e hy⟩

private theorem not_centralInvolutionsAreSquares_prod_C2 (G : Type) [Group G] :
    ¬ CentralInvolutionsAreSquares (G × C2) := by
  let t : C2 := Multiplicative.ofAdd 1
  have ht : t * t = 1 := by decide +kernel
  have hn : t ≠ 1 := by decide +kernel
  have hC2 : ∀ x : C2, x * x = 1 := by decide +kernel
  intro h
  have hmem : (1, t) ∈ Subgroup.center (G × C2) := by
    rw [Subgroup.center_prod, CommGroup.center_eq_top]
    exact ⟨(Subgroup.center G).one_mem, Subgroup.mem_top _⟩
  have hsq : ((1, t) : G × C2) * (1, t) = 1 := Prod.ext (one_mul _) ht
  obtain ⟨y, hy⟩ := h (1, t) hmem hsq
  exact hn ((congrArg Prod.snd hy).symm.trans (hC2 y.2))

private noncomputable def squaresToOneCount (G : Type) [Group G] : ℕ :=
  Nat.card {x : G // x * x = 1}

private theorem squaresToOneCount_eq_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) : squaresToOneCount G = squaresToOneCount H := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change x * x = 1 ↔ e x * e x = 1
  rw [← e.map_mul, ← e.map_one]
  exact e.injective.eq_iff.symm

private noncomputable def witnessInvariants (G : Type) [Group G] : ℕ × ℕ × ℕ :=
  (Monoid.exponent G, squaresToOneCount G, Nat.card (Subgroup.center G))

private theorem witnessInvariants_eq_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) : witnessInvariants G = witnessInvariants H :=
  Prod.ext (Monoid.exponent_eq_of_mulEquiv e)
    (Prod.ext (squaresToOneCount_eq_of_mulEquiv e) (Nat.card_congr (Subgroup.centerCongr e).toEquiv))

private def orderSixtyFourGroups : Fin 13 → FiniteGrp.{0} :=
  ![FiniteGrp.of (C 64), FiniteGrp.of (C 16 × C 4),
    FiniteGrp.of (C 8 × C 8), FiniteGrp.of (C 4 × C 4 × C 4),
    FiniteGrp.of (DihedralGroup 32), FiniteGrp.of (QuaternionGroup 16),
    FiniteGrp.of (DihedralGroup 8 × C 4), FiniteGrp.of (QuaternionGroup 4 × C 4),
    FiniteGrp.of (DihedralGroup 4 × C 8), FiniteGrp.of (QuaternionGroup 2 × C 8),
    FiniteGrp.of (DihedralGroup 4 × DihedralGroup 4), FiniteGrp.of (DihedralGroup 4 × QuaternionGroup 2),
    FiniteGrp.of (QuaternionGroup 2 × QuaternionGroup 2)]

private theorem card_C (n : ℕ) [NeZero n] : Fintype.card (C n) = n := ZMod.card n

private theorem orderSixtyFourGroups_card (i : Fin 13) : Nat.card (orderSixtyFourGroups i) = 64 := by
  fin_cases i <;>
    norm_num [orderSixtyFourGroups, FiniteGrp.of, Fintype.card_prod, card_C,
      DihedralGroup.card, QuaternionGroup.card]

private def orderSixtyFourInvariants : Fin 13 → ℕ × ℕ × ℕ :=
  ![(64, 2, 64), (16, 4, 64), (8, 4, 64), (4, 8, 64),
    (32, 34, 2), (32, 2, 2), (8, 20, 8), (8, 4, 8),
    (8, 12, 16), (8, 4, 16), (4, 36, 4), (4, 12, 4),
    (4, 4, 4)]

private theorem orderSixtyFourGroups_invariants (i : Fin 13) :
    witnessInvariants (orderSixtyFourGroups i) = orderSixtyFourInvariants i := by
  fin_cases i
  case' «0» => change witnessInvariants (C 64) = (64, 2, 64)
  case' «1» => change witnessInvariants (C 16 × C 4) = (16, 4, 64)
  case' «2» => change witnessInvariants (C 8 × C 8) = (8, 4, 64)
  case' «3» => change witnessInvariants (C 4 × C 4 × C 4) = (4, 8, 64)
  case' «4» => change witnessInvariants (DihedralGroup 32) = (32, 34, 2)
  case' «5» => change witnessInvariants (QuaternionGroup 16) = (32, 2, 2)
  case' «6» => change witnessInvariants (DihedralGroup 8 × C 4) = (8, 20, 8)
  case' «7» => change witnessInvariants (QuaternionGroup 4 × C 4) = (8, 4, 8)
  case' «8» => change witnessInvariants (DihedralGroup 4 × C 8) = (8, 12, 16)
  case' «9» => change witnessInvariants (QuaternionGroup 2 × C 8) = (8, 4, 16)
  case' «10» => change witnessInvariants (DihedralGroup 4 × DihedralGroup 4) = (4, 36, 4)
  case' «11» => change witnessInvariants (DihedralGroup 4 × QuaternionGroup 2) = (4, 12, 4)
  case' «12» => change witnessInvariants (QuaternionGroup 2 × QuaternionGroup 2) = (4, 4, 4)
  all_goals
    unfold witnessInvariants
    apply Prod.ext
    · norm_num [witnessInvariants, Monoid.exponent_prod, ZMod.exponent, DihedralGroup.exponent,
        QuaternionGroup.exponent, lcm_eq_nat_lcm]
    · apply Prod.ext
      · rw [squaresToOneCount, Nat.card_eq_fintype_card]
        decide +kernel
      · rw [Nat.card_eq_fintype_card]
        decide +kernel

private theorem orderSixtyFourInvariants_injective : Function.Injective orderSixtyFourInvariants := by
  decide +kernel

private theorem orderSixtyFourGroups_central_involutions (i : Fin 13) :
    CentralInvolutionsAreSquares (orderSixtyFourGroups i) := by
  fin_cases i
  case' «0» => change CentralInvolutionsAreSquares (C 64)
  case' «1» => change CentralInvolutionsAreSquares (C 16 × C 4)
  case' «2» => change CentralInvolutionsAreSquares (C 8 × C 8)
  case' «3» => change CentralInvolutionsAreSquares (C 4 × C 4 × C 4)
  case' «4» => change CentralInvolutionsAreSquares (DihedralGroup 32)
  case' «5» => change CentralInvolutionsAreSquares (QuaternionGroup 16)
  case' «6» => change CentralInvolutionsAreSquares (DihedralGroup 8 × C 4)
  case' «7» => change CentralInvolutionsAreSquares (QuaternionGroup 4 × C 4)
  case' «8» => change CentralInvolutionsAreSquares (DihedralGroup 4 × C 8)
  case' «9» => change CentralInvolutionsAreSquares (QuaternionGroup 2 × C 8)
  case' «10» => change CentralInvolutionsAreSquares (DihedralGroup 4 × DihedralGroup 4)
  case' «11» => change CentralInvolutionsAreSquares (DihedralGroup 4 × QuaternionGroup 2)
  case' «12» => change CentralInvolutionsAreSquares (QuaternionGroup 2 × QuaternionGroup 2)
  all_goals
    unfold CentralInvolutionsAreSquares
    decide +kernel

/-- At least thirteen isomorphism classes of groups of order sixty-four
lie outside the doubling image of the classes of order thirty-two. -/
theorem g_thirty_two_add_thirteen_le_g_sixty_four : g 32 + 13 ≤ g 64 := by
  classical
  let A := cls '' {G : FiniteGrp.{0} | Nat.card G = 32}
  let B := cls '' {G : FiniteGrp.{0} | Nat.card G = 64}
  let I := doubleClass '' A
  let f (i : Fin 13) := cls (orderSixtyFourGroups i)
  let S := Set.range f
  have hf : Function.Injective f := by
    intro i j h
    obtain ⟨e⟩ := (cls_eq_iff (orderSixtyFourGroups i) (orderSixtyFourGroups j)).1 h
    apply orderSixtyFourInvariants_injective
    rw [← orderSixtyFourGroups_invariants, ← orderSixtyFourGroups_invariants]
    exact witnessInvariants_eq_of_mulEquiv e
  have hI : I ⊆ B := (doubleClass_mapsTo 32).image_subset
  have hS : S ⊆ B := by
    rintro _ ⟨i, rfl⟩
    exact ⟨orderSixtyFourGroups i, orderSixtyFourGroups_card i, rfl⟩
  have hdisjoint : Disjoint I S := by
    apply Set.disjoint_left.mpr
    intro _ hx hy
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨_, ⟨G, -, rfl⟩, h⟩ := hx
    rw [doubleClass_cls, cls_eq_iff] at h
    obtain ⟨e⟩ := h
    exact not_centralInvolutionsAreSquares_prod_C2 G
      (centralInvolutionsAreSquares_of_mulEquiv e.symm (orderSixtyFourGroups_central_involutions i))
  have hb := Set.ncard_le_ncard (Set.union_subset hI hS) (classes_finite 64)
  have hIfinite : I.Finite := (classes_finite 32).image doubleClass
  rw [Set.ncard_union_eq hdisjoint hIfinite (Set.finite_range f),
    Set.ncard_range_of_injective hf, Nat.card_fin] at hb
  have hi : I.ncard = g 32 := (doubleClass_injOn 32).ncard_image
  rw [hi] at hb
  exact hb

end Erdos1160

/-- info: 'Erdos1160.g_thirty_two_add_thirteen_le_g_sixty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_thirty_two_add_thirteen_le_g_sixty_four
