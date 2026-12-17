module

public import Erdos1160.FiniteNoncentralThirdLayerTwo
public import Erdos1160.TwoGroupFiniteCentralRows
public import Erdos1160.TwoGroupFiniteRankOneFourRows
import all Erdos1160.TwoGroupFiniteCentralRows
import all Erdos1160.TwoGroupFiniteRankOneFourRows

/-!
# The residual class count for the dyadic table

The verified chart counts remove the central first layers, the noncentral
first layers with next layer of order two, and the two rank-one cases with
central elementary next layer of order four.
-/

public section

open Finset Subgroup Erdos1160.Higman
open scoped commutatorElement

namespace Erdos1160

/-- The groups outside the three verified contributions for the first five rows. -/
@[expose] def FiniteDyadicResidual (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  ¬ R ≤ center G ∧ 4 ≤ Nat.card (exponentTwoLayer R) ∧
    ¬ (HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G)

/-- The residual classes and the established contributions fit the integer bit allowance. -/
@[expose] def FiniteDyadicResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicResidual (2 ^ n) + (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19)) ≤ 2 ^ u

private theorem central_of_nextLayer_card_one {G : Type*} [Group G]
    (h : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 1) :
    exponentTwoLayer (⊤ : Subgroup G) ≤ center G := by
  intro x hx
  rw [mem_center_iff]
  intro y
  have hc : ⁅x, y⁆ ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) :=
    mem_sup_left (commutator_mem_commutator hx (mem_top y))
  rw [Subgroup.card_eq_one.mp h, Subgroup.mem_bot] at hc
  exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm

private theorem central_row_budget_tight {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith (fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 50) := by
  refine (central_firstLayer_classes_le_centralRowExponent n).trans (Nat.pow_le_pow_right (by decide) ?_)
  interval_cases n <;> decide +kernel

private theorem rankOneFour_row_budget_tight {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith (fun G => HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G)
      (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 19) := by
  refine (four_rankOne_count_le_row_exponent n).trans (Nat.pow_le_pow_right (by decide) ?_)
  interval_cases n <;> decide +kernel

private theorem twoGroupCount_of_finiteDyadicResidualBounds {n a b c : ℕ}
    (hcentral : gWith (fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (2 ^ n) ≤ a)
    (htwo : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) ≤ b)
    (hfour : gWith (fun G => HasCentralThirdLayerFourSpanningRankOne G ∨
      HasCentralThirdLayerFourLineRankOne G) (2 ^ n) ≤ c)
    (hbudget : gWith FiniteDyadicResidual (2 ^ n) + (a + b + c) ≤ 2 ^ (twoGroupBound n / 4)) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  let A (G : FiniteGrp.{0}) := exponentTwoLayer (⊤ : Subgroup G) ≤ center G
  let B := HasNoncentralSecondLayerAndThirdLayerOrderTwo
  let C (G : FiniteGrp.{0}) := HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![A, B, C, FiniteDyadicResidual]
  have hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → True → ∃ i, F i G := by
    intro G hG _
    by_cases hA : A G
    · exact ⟨0, hA⟩
    by_cases hC : C G
    · exact ⟨2, hC⟩
    let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
    have hdvd : Nat.card K ∣ 2 ^ n := hG ▸ card_subgroup_dvd_card K
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases s with _ | s
    · exact (hA (central_of_nextLayer_card_one hs)).elim
    rcases s with _ | s
    · exact ⟨1, hs, hA⟩
    · refine ⟨3, hA, ?_, hC⟩
      exact hs.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s + 1 + 1)
  have hg : g (2 ^ n) = gWith (fun _ => True) (2 ^ n) := by simp [g, gWith]
  have hsum : g (2 ^ n) ≤ gWith A (2 ^ n) + gWith B (2 ^ n) + gWith C (2 ^ n) +
      gWith FiniteDyadicResidual (2 ^ n) := by
    rw [hg]
    simpa [F, Fin.sum_univ_succ, add_assoc] using gWith_le_sum_of_order_cover F hcover
  change gWith A (2 ^ n) ≤ a at hcentral
  change gWith B (2 ^ n) ≤ b at htwo
  change gWith C (2 ^ n) ≤ c at hfour
  have hcount : g (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4) := by omega
  calc
    _ ≤ (2 ^ (twoGroupBound n / 4)) ^ 4 := Nat.pow_le_pow_left hcount 4
    _ = 2 ^ (twoGroupBound n / 4 * 4) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

/-- Only the residual budget remains to certify a first-five-row entry. -/
theorem twoGroupCount_of_finiteDyadicResidualBudget {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hbudget : FiniteDyadicResidualBudget n) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n :=
  twoGroupCount_of_finiteDyadicResidualBounds (central_row_budget_tight hn hn')
    (gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite_rows hn hn')
    (rankOneFour_row_budget_tight hn hn') hbudget

/-- The established families use their individual chart exponents in each row. -/
def FiniteDyadicResidualProfileBudget (n : ℕ) : Prop :=
  gWith FiniteDyadicResidual (2 ^ n) + (2 ^ centralRowExponent n +
    2 ^ noncentralThirdLayerTwoFiniteExponent n + 2 ^ fourRankOneRowExponent n) ≤
      2 ^ (twoGroupBound n / 4)

/-- A row follows from the residual budget with the established chart counts. -/
theorem twoGroupCount_of_finiteDyadicResidualProfileBudget {n : ℕ}
    (hbudget : FiniteDyadicResidualProfileBudget n) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n :=
  twoGroupCount_of_finiteDyadicResidualBounds (central_firstLayer_classes_le_centralRowExponent n)
    (gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_finite n)
    (four_rankOne_count_le_row_exponent n) hbudget

end Erdos1160

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicResidualBudget

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicResidualProfileBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicResidualProfileBudget
