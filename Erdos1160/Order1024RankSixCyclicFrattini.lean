module

public import Erdos1160.Order512RankFiveCyclicFrattini
public import Erdos1160.CoupledNormalizedActiveLiftCount
import all Erdos1160.Order512RankFiveCyclicFrattini

/-!
# Cyclic noncentral Frattini subgroups at rank six

The same odd-square argument applies to the six-dimensional binary
quotient. The five passive lifts give ten passive swap positions.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- Rank six with a cyclic noncentral Frattini subgroup of order sixteen. -/
def RankSixCyclicSixteenNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* CyclicFrattiniSixteen) ∧ ¬ frattini P ≤ center P

local instance : Fintype CyclicFrattiniSixteen := inferInstanceAs (Fintype (ZMod 16))
local instance : DecidableEq CyclicFrattiniSixteen := inferInstanceAs (DecidableEq (ZMod 16))

private theorem cyclicSixteen_inversion_sq : cyclicSixteenUnitAut 7 ^ 2 = 1 := by
  apply MulEquiv.ext
  intro a
  have h : ∀ b : CyclicFrattiniSixteen,
      cyclicSixteenUnitMap 7 (cyclicSixteenUnitMap 7 b) = b := by
    decide +kernel
  exact h a

private theorem cyclicSixteen_inversion_ne_one : cyclicSixteenUnitAut 7 ≠ 1 := by
  intro h
  let a : CyclicFrattiniSixteen := Multiplicative.ofAdd 1
  have he : cyclicSixteenUnitMap 7 a = a :=
    congrArg (fun α : MulAut CyclicFrattiniSixteen => α a) h
  exact (by decide +kernel : cyclicSixteenUnitMap 7 a ≠ a) he

private theorem cyclicSixteen_inversion_fixed_le :
    Nat.card {z : CyclicFrattiniSixteen // cyclicSixteenUnitAut 7 z = z} ≤ 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem cyclicSixteen_inversion_norm_ker_le :
    Nat.card {z : CyclicFrattiniSixteen // z * cyclicSixteenUnitAut 7 z = 1} ≤ 2 * 8 := by
  have hk := Nat.card_le_card_of_injective
    (fun z : {z : CyclicFrattiniSixteen // z * cyclicSixteenUnitAut 7 z = 1} => z.val)
    Subtype.val_injective
  have hN : Nat.card CyclicFrattiniSixteen = 16 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hN] at hk
  exact hk

private theorem rank_six_cyclic_passive_swaps_card :
    Nat.card (SingleActivePassiveSwapPosition 5) = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The cyclic noncentral Frattini family at rank six and order 1024
has at most thirty-one bits of coupled extension data. -/
theorem order1024_rank_six_cyclic_noncentral_frattini_le :
    gWith RankSixCyclicSixteenNoncentralFrattini 1024 ≤ 2 ^ 31 := by
  have h := gWith_coupled_active_lifts_le_of_norm_bound
    RankSixCyclicSixteenNoncentralFrattini 1024 5 2 8 (cyclicSixteenUnitAut 7)
    cyclicSixteen_inversion_ne_one cyclicSixteen_inversion_sq cyclicSixteen_inversion_fixed_le
    cyclicSixteen_inversion_norm_ker_le (cyclicBinaryQuotient_square (d := 6)) (by
      rintro P hP ⟨hr, hu, hn⟩
      exact cyclicSixteen_chart_cover 5 P (IsPGroup.of_card (n := 10) hP) hr hu hn)
  rw [rank_six_cyclic_passive_swaps_card] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_cyclic_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_cyclic_noncentral_frattini_le
