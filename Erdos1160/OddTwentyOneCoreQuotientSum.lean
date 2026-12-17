module

public import Erdos1160.Hypotheses
public import Erdos1160.OddTwentyOneCoreQuotientCover
public import Erdos1160.OddTwentyOneLowRankCoreCount
public import Erdos1160.RestrictedKernelCount

import all Erdos1160.OddExtensionFibers
import all Erdos1160.RestrictedQuotientExtensionCount
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

/-!
# Summing core quotient counts at odd part twenty-one
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A bounded binary exponent and a core-free quotient witness an extension
family at odd part twenty-one. -/
def OddTwentyOneCoreQuotientFamily
    (F : ℕ → FiniteGrp.{0} → FiniteGrp.{0} → Prop) (a : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ u ≤ 18, u ≤ a ∧ ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u * 21 ∧
    OddTwentyOneCoreQuotient Q ∧ F (a - u) Q E

/-- Sum a uniform count over the quotient classes and their at most
nineteen binary exponents. -/
theorem gWith_odd_twenty_one_core_quotient_family_le
    (F : ℕ → FiniteGrp.{0} → FiniteGrp.{0} → Prop) (a B : ℕ)
    (htransport : ∀ (r : ℕ) (Q Q' E : FiniteGrp.{0}), (Q' ≃* Q) → F r Q E → F r Q' E)
    (hB : ∀ u ≤ 18, u ≤ a → ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u * 21 →
      OddTwentyOneCoreQuotient Q → gWith (F (a - u) Q) (2 ^ a * 21) ≤ B) :
    gWith (OddTwentyOneCoreQuotientFamily F a) (2 ^ a * 21) ≤ 2 ^ 1325 * B := by
  classical
  let n := 2 ^ a * 21
  let U := {u : Fin 19 // u.val ≤ a}
  let P (u : U) (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u.1.val * 21 ∧
    OddTwentyOneCoreQuotient Q ∧ F (a - u.1.val) Q E
  have hcover : gWith (OddTwentyOneCoreQuotientFamily F a) n ≤ ∑ u : U, gWith (P u) n := by
    apply gWith_le_sum_of_cover
    rintro E _ ⟨u, hu, hua, h⟩
    exact ⟨⟨⟨u, Nat.lt_succ_of_le hu⟩, hua⟩, h⟩
  have hpoint (u : U) : gWith (P u) n ≤ 2 ^ 1320 * B := by
    have hu : u.1.val ≤ 18 := Nat.le_of_lt_succ u.1.isLt
    have h := gWith_by_restricted_kernel_le OddTwentyOneCoreQuotient (F (a - u.1.val))
      (2 ^ u.1.val * 21) n B (htransport (a - u.1.val)) (hB u.1.val hu u.2)
    exact h.trans (Nat.mul_le_mul_right _ (gWith_odd_twenty_one_core_quotient_le hu))
  have hU : Fintype.card U ≤ 19 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin 19]
    exact Finite.card_subtype_le _
  calc
    _ ≤ ∑ u : U, gWith (P u) n := hcover
    _ ≤ ∑ _u : U, 2 ^ 1320 * B := sum_le_sum fun u _ => hpoint u
    _ = Fintype.card U * (2 ^ 1320 * B) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rfl
    _ ≤ 2 ^ 5 * (2 ^ 1320 * B) := Nat.mul_le_mul_right _ (hU.trans (by decide))
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- The same class sum accepts a real upper bound on each fixed quotient. -/
theorem gWith_odd_twenty_one_core_quotient_family_real_le
    (F : ℕ → FiniteGrp.{0} → FiniteGrp.{0} → Prop) (a : ℕ) (B : ℝ) (hB₀ : 0 ≤ B)
    (htransport : ∀ (r : ℕ) (Q Q' E : FiniteGrp.{0}), (Q' ≃* Q) → F r Q E → F r Q' E)
    (hB : ∀ u ≤ 18, u ≤ a → ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u * 21 →
      OddTwentyOneCoreQuotient Q → (gWith (F (a - u) Q) (2 ^ a * 21) : ℝ) ≤ B) :
    (gWith (OddTwentyOneCoreQuotientFamily F a) (2 ^ a * 21) : ℝ) ≤ (2 : ℝ) ^ 1325 * B := by
  have h := gWith_odd_twenty_one_core_quotient_family_le F a ⌊B⌋₊ htransport
    (fun u hu hua Q hQ hcore => Nat.le_floor (hB u hu hua Q hQ hcore))
  calc
    _ ≤ (2 : ℝ) ^ 1325 * (⌊B⌋₊ : ℝ) := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hB₀) (by positivity)

/-- The summed extension family with binary core rank at most five sixths
of its binary exponent. -/
abbrev OddTwentyOneLowRankCoreFamily (a : ℕ) (E : FiniteGrp.{0}) : Prop :=
  OddTwentyOneCoreQuotientFamily OddTwentyOneLowRankCoreExtension a E

/-- The low-rank count sums the fixed-quotient chart bounds at every
allowable quotient exponent. -/
theorem gWith_odd_twenty_one_low_rank_core_family_le (a : ℕ) :
    gWith (OddTwentyOneLowRankCoreFamily a) (2 ^ a * 21) ≤
      g (2 ^ a) * 2 ^ (5 * a * a / 6 + 398 * a + 1325) := by
  let w := 5 * a * a / 6 + 398 * a
  have hcount : gWith (OddTwentyOneLowRankCoreFamily a) (2 ^ a * 21) ≤
      2 ^ 1325 * (g (2 ^ a) * 2 ^ w) := by
    apply gWith_odd_twenty_one_core_quotient_family_le
    · rintro r Q Q' E e ⟨N, hN, hrank, ⟨S⟩⟩
      exact ⟨N, hN, hrank, ⟨changeQuotient e.symm S⟩⟩
    · intro u hu hua Q hQ _
      let r := a - u
      have hsum : r + u = a := Nat.sub_add_cancel hua
      have hr : r ≤ a := Nat.sub_le _ _
      have hfirst : u * (r + u) ≤ 18 * a := by
        rw [hsum]
        exact Nat.mul_le_mul_right _ hu
      have hdiv : 5 * r * r / 6 ≤ 5 * a * a / 6 :=
        Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hr)
      have hlin : 2 * r ≤ 2 * a := Nat.mul_le_mul_left _ hr
      have hcross : 21 * u * r ≤ 378 * a :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 21 hu) hr
      have hweight : u * (r + u) + 5 * r * r / 6 + 2 * r + 21 * u * r ≤ w := by
        dsimp only [w]
        omega
      have h := gWith_odd_twenty_one_low_rank_core_fixed_quotient_le r u Q hQ
      rw [hsum] at h hweight
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hweight))
  calc
    _ ≤ 2 ^ 1325 * (g (2 ^ a) * 2 ^ w) := hcount
    _ = g (2 ^ a) * (2 ^ 1325 * 2 ^ w) := mul_left_comm _ _ _
    _ = _ := by rw [← pow_add, Nat.add_comm 1325 w]

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_low_rank_core_family_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_low_rank_core_family_le
