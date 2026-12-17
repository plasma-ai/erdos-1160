module

public import Erdos1160.NonsolvableOddTwentyOneSylowSeven
public import Erdos1160.OddTwentyOneIndexTwoTower
public import Erdos1160.OddTwentyOneOrder336Budget
public import Erdos1160.OddTwentyOneSmallCoreBudget

import Erdos1160.SolvableOddCoreQuotient

/-!
# Nonsolvable Sylow core quotients with eight Sylow seven subgroups
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneEightSylowSevenPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneEightSylowSevenPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Lift the order-336 sign kernel through the binary core. -/
theorem oddTwentyOneIndexTwoFamily_of_order336_sylow_core
    {E : FiniteGrp.{0}} (P : Sylow 2 E) {r : ℕ} (hker : Nat.card P.normalCore = 2 ^ r)
    (hQ : Nat.card (E ⧸ P.normalCore) = 336)
    (h8 : Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 8)
    (hns : ¬ Group.IsSolvable (E ⧸ P.normalCore)) :
    OddTwentyOneIndexTwoFamily r E := by
  have hcore : ∀ N : Subgroup (E ⧸ P.normalCore), N.Normal → IsPGroup 2 N → N = ⊥ :=
    fun N hN hP => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hP
  obtain ⟨K, hK, hidx, _, h8K, _, _, _⟩ :=
    exists_sign_kernel_order_one_hundred_sixty_eight_of_card_three_hundred_thirty_six hQ h8 hns hcore
  let : K.Normal := hK
  exact oddTwentyOneIndexTwoFamily_of_quotient (QuotientGroup.mk' P.normalCore)
    (QuotientGroup.mk'_surjective P.normalCore) (by rwa [QuotientGroup.ker_mk'])
    hQ hns hcore K hidx h8K

/-- The quotient by the binary core is nonsolvable and has eight Sylow
seven subgroups. -/
def HasNonsolvableBinaryCoreQuotientWithEightSylowSeven (E : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 E, ¬ Group.IsSolvable (E ⧸ P.normalCore) ∧
    Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 8

/-- Every nonsolvable quotient with eight Sylow seven subgroups belongs to
the order-168 family or its order-336 index-two lift. -/
theorem odd_twenty_one_eight_sylow_seven_core_cover {E : FiniteGrp.{0}} {a : ℕ}
    (hE : Nat.card E = 2 ^ a * 21) (h : HasNonsolvableBinaryCoreQuotientWithEightSylowSeven E) :
    (3 ≤ a ∧ OddTwentyOneSmallCoreQuotientFamily (a - 3) E) ∨
      (4 ≤ a ∧ OddTwentyOneIndexTwoFamily (a - 4) E) := by
  obtain ⟨P, hns, h8⟩ := h
  obtain ⟨u, hu, hQ, _⟩ := exists_card_sylow_core_quotient P hE (by decide)
  have hcore : ∀ N : Subgroup (E ⧸ P.normalCore), N.Normal → IsPGroup 2 N → N = ⊥ :=
    fun N hN hP => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hP
  obtain ⟨r, hr⟩ := (P.isPGroup'.to_le P.normalCore_le).exists_card_eq
  have hsum : r + u = a := by
    have hprod := P.normalCore.card_mul_index
    rw [hr, P.normalCore.index_eq_card, hQ, ← mul_assoc, ← pow_add, hE] at hprod
    exact (Nat.pow_right_injective (by decide)) (Nat.eq_of_mul_eq_mul_right (by decide) hprod)
  have hker : Nat.card P.normalCore = 2 ^ (a - u) := by
    rw [hr, show a - u = r by omega]
  rcases core_exponent_eq_three_or_four_of_eight_sylow_seven hQ h8 hns hcore with rfl | rfl
  · exact Or.inl ⟨hu, FiniteGrp.of (E ⧸ P.normalCore), hQ, h8,
      hker ▸ extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl (E ⧸ P.normalCore))⟩
  · exact Or.inr ⟨hu, oddTwentyOneIndexTwoFamily_of_order336_sylow_core P hker hQ h8 hns⟩

/-- All nonsolvable binary core quotients with eight Sylow seven subgroups
fit the per-order allowance from exponent 256. -/
theorem mul_odd_twenty_one_eight_sylow_seven_core_count_le {M C a m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 2 * L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven (2 ^ a * 21) ≤
      g (2 ^ m) := by
  let n := 2 ^ a * 21
  let A (E : FiniteGrp.{0}) := 3 ≤ a ∧ OddTwentyOneSmallCoreQuotientFamily (a - 3) E
  let B (E : FiniteGrp.{0}) := 4 ≤ a ∧ OddTwentyOneIndexTwoFamily (a - 4) E
  have hc : gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n ≤
      gWith A n + gWith B n := by
    have hsub : classesWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n ⊆
        classesWith A n ∪ classesWith B n := by
      rintro _ ⟨E, ⟨hE, h⟩, rfl⟩
      rcases odd_twenty_one_eight_sylow_seven_core_cover hE h with hA | hB
      · exact Or.inl ⟨E, ⟨hE, hA⟩, rfl⟩
      · exact Or.inr ⟨E, ⟨hE, hB⟩, rfl⟩
    exact (Set.ncard_le_ncard hsub ((classesWith_finite A n).union
      (classesWith_finite B n))).trans (Set.ncard_union_le _ _)
  have hA : 2 * (L * 2 ^ m * gWith A n) ≤ g (2 ^ m) := by
    by_cases ha : 3 ≤ a
    · have heq : n = 2 ^ (a - 3) * 168 := by
        dsimp only [n]
        rw [show (168 : ℕ) = 2 ^ 3 * 21 from rfl, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel ha]
      have hn' : n < 2 ^ m := hn
      have hb := mul_odd_twenty_one_small_core_quotient_le hpower hm hM hbudget (heq ▸ hn')
      simpa only [A, ha, true_and, heq, Nat.mul_assoc] using hb
    · have hzero : classesWith A n = ∅ := by
        ext x
        constructor
        · rintro ⟨E, ⟨_, hE⟩, _⟩
          exact (ha hE.1).elim
        · simp
      have : gWith A n = 0 := by
        change (classesWith A n).ncard = 0
        rw [hzero, Set.ncard_empty]
      simp [this]
  have hB : 2 * (L * 2 ^ m * gWith B n) ≤ g (2 ^ m) := by
    by_cases ha : 4 ≤ a
    · have heq : n = 2 ^ (a - 4) * 336 := by
        dsimp only [n]
        rw [show (336 : ℕ) = 2 ^ 4 * 21 from rfl, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel ha]
      have hn' : n < 2 ^ m := hn
      have hb := mul_odd_twenty_one_order336_count_le hpower hm hM hbudget (heq ▸ hn')
        (gWith_odd_twenty_one_index_two_family_le (a - 4))
      simpa only [B, ha, true_and, heq, Nat.mul_assoc] using hb
    · have hzero : classesWith B n = ∅ := by
        ext x
        constructor
        · rintro ⟨E, ⟨_, hE⟩, _⟩
          exact (ha hE.1).elim
        · simp
      have : gWith B n = 0 := by
        change (classesWith B n).ncard = 0
        rw [hzero, Set.ncard_empty]
      simp [this]
  apply (Nat.mul_le_mul_left (L * 2 ^ m) hc).trans
  rw [Nat.mul_add]
  omega

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_eight_sylow_seven_core_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_eight_sylow_seven_core_count_le
