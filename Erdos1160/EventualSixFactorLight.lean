module

public import Erdos1160.EventualLightDivisorBudget
public import Erdos1160.StrictHighSixFactorRemainder
public import Erdos1160.HigherProjectiveProductTerminals
public import Erdos1160.ProjectiveSymplecticTerminals
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases

/-! # Terminal families with vanishing relative count on binary-light rows -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The actual radical-free class census at the order of the terminal fits its allowance. -/
def HasAffordableRadicalFreeOrder (b : ℕ) (D : FiniteGrp.{0}) : Prop :=
  let d := Nat.card D
  gWith (fun F => solvableRadical F = ⊥) d ≤ 2 ^ b * chiefFactorEnvelope d

theorem hasAffordableRadicalFreeOrder_mulEquiv_iff (b : ℕ) (D F : FiniteGrp.{0}) (e : D ≃* F) :
    HasAffordableRadicalFreeOrder b D ↔ HasAffordableRadicalFreeOrder b F := by
  simp only [HasAffordableRadicalFreeOrder, Nat.card_congr e.toEquiv]

theorem gWith_affordable_radical_free_order_le (b d : ℕ) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasAffordableRadicalFreeOrder b E) d ≤
      2 ^ b * chiefFactorEnvelope d := by
  by_cases h : gWith (fun F => solvableRadical F = ⊥) d ≤ 2 ^ b * chiefFactorEnvelope d
  · exact (Higman.gWith_le_of_order_cover (Q := fun F => solvableRadical F = ⊥) fun _ _ h => h.1).trans h
  · have hz : gWith (fun E => solvableRadical E = ⊥ ∧ HasAffordableRadicalFreeOrder b E) d = 0 := by
      change (classesWith _ d).ncard = 0
      rw [Set.ncard_eq_zero (classesWith_finite _ _)]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨E, ⟨hE, _, hcost⟩, _⟩
      exact h (by simpa only [HasAffordableRadicalFreeOrder, hE] using hcost)
    simp [hz]

def eventualLightSocleBits (m : ℕ) : ℕ := binaryLightSocleBits m + m / 4 - 4

/-- Independently supported root counts for the actual solvable-radical quotient. -/
def eventualLightTerminalFamily (a : ℕ → ℕ) (b : ℕ) : Fin 11 → FiniteGrp.{0} → Prop :=
  ![HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus b,
    HasLowCostSocleProfileWith (fun r => gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r) b,
    HasAffordableRadicalFreeOrder b,
    HasTerminalPermutationDegree (terminalPermutationDegreeBudget b),
    HasCollectiveRankSocle a,
    HasProjectiveRepresentationOrProductSocle,
    HasFiveFactorOrClassicalProductSocle,
    HasHigherProjectiveSocleWithRankTwoQuotient,
    IsHigherProjectiveDiagonalType,
    IsHigherProjectiveSpecialLinearProduct,
    IsHighRankOddProjectiveSymplecticType]

def HasEventualLightTerminal (a : ℕ → ℕ) (m : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ i, eventualLightTerminalFamily a (eventualLightSocleBits m) i D

theorem hasEventualLightTerminal_mulEquiv_iff (a : ℕ → ℕ) (m : ℕ) (D E : FiniteGrp.{0}) (e : D ≃* E) :
    HasEventualLightTerminal a m D ↔ HasEventualLightTerminal a m E := by
  apply exists_congr
  intro i
  fin_cases i
  · exact hasLowCostSocleProfileWith_mulEquiv_iff _ _ D E e
  · exact hasLowCostSocleProfileWith_mulEquiv_iff _ _ D E e
  · exact hasAffordableRadicalFreeOrder_mulEquiv_iff _ D E e
  · exact hasTerminalPermutationDegree_mulEquiv_iff _ D E e
  · exact hasCollectiveRankSocle_mulEquiv_iff a D E e
  · exact hasProjectiveRepresentationOrProductSocle_mulEquiv_iff D E e
  · exact hasFiveFactorOrClassicalProductSocle_mulEquiv_iff D E e
  · exact hasHigherProjectiveSocleWithRankTwoQuotient_mulEquiv_iff D E e
  · exact isHigherProjectiveDiagonalType_mulEquiv_iff D E e
  · exact isHigherProjectiveSpecialLinearProduct_mulEquiv_iff D E e
  · exact isHighRankOddProjectiveSymplecticType_mulEquiv_iff D E e

/-- The eleven terminal censuses fit a fixed multiplier on every binary-light row. -/
theorem mul_sum_light_six_factor_le {m L : ℕ} (a : ℕ → ℕ)
    (hm : 256 ≤ m) (hL : L ≤ 2^(m/4+6)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn (HasEventualLightTerminal a m)) n) ≤ g (2 ^ m) := by
  apply mul_sum_light_radical_quotients_le hm hL (hasEventualLightTerminal_mulEquiv_iff a m)
  intro n hn hnm _ _ d hdn
  have hd := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdn) hn
  have hdle := (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hdn)).trans hnm.le
  let b := eventualLightSocleBits m
  have hbase : 135 * (2 * m + 8) + (240 * m ^ 2 + 240 * m + 1080) ≤ m ^ 3 := by
    nlinarith only [Nat.mul_le_mul_right (m ^ 2) hm, Nat.mul_le_mul_right m hm, hm]
  have hb : 2 * m + 2 ≤ b := by
    dsimp [b, eventualLightSocleBits, binaryLightSocleBits]
    omega
  have hdB : d ^ 2 ≤ 2 ^ b := (Nat.pow_le_pow_left hdle 2).trans (by rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega)
  have hf : 4 * d ^ 2 ≤ 2 ^ b := by
    calc
      4 * d ^ 2 ≤ 4 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdle 2)
      _ = 2 ^ (2 * m + 2) := by rw [pow_add, Nat.mul_comm 2 m, pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hb
  have he : d ^ (2 * d.primeFactorsList.length) ≤ chiefFactorEnvelope d :=
    Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d)
  have hfact : 2 ^ b ≤ 2 ^ b * chiefFactorEnvelope d := Nat.le_mul_of_pos_right _ (chiefFactorEnvelope_pos hd)
  have heB : chiefFactorEnvelope d ≤ 2 ^ b * chiefFactorEnvelope d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)
  let P := eventualLightTerminalFamily a b
  have hsub (Q : FiniteGrp.{0} → Prop) : gWith (fun E => solvableRadical E = ⊥ ∧ Q E) d ≤ gWith Q d :=
    Higman.gWith_le_of_order_cover fun _ _ h => h.2
  have hcost (i : Fin 11) : gWith (fun E => solvableRadical E = ⊥ ∧ P i E) d ≤ 2 ^ b * chiefFactorEnvelope d := by
    fin_cases i
    · exact gWith_low_cost_radical_free_le_with _ gWith_simple_le_rankSylowNormalizerSimpleCensus b d hd
    · exact gWith_low_cost_radical_free_le_with _ (fun _ => le_rfl) b d hd
    · exact gWith_affordable_radical_free_order_le b d
    · exact (hsub _).trans ((gWith_terminalPermutationDegree_le _ d).trans ((Nat.pow_le_pow_right (by decide) (terminalPermutationDegreeBudget_cost b)).trans (Nat.le_mul_of_pos_right _ (chiefFactorEnvelope_pos hd))))
    · exact (gWith_collectiveRankSocle_le_envelope a d hd).trans heB
    · exact (hsub _).trans ((gWith_projective_representation_or_product_socle_le d hd).trans (by rw [← pow_mul]; exact Nat.mul_le_mul hf he))
    · exact (hsub _).trans ((gWith_fiveFactorOrClassical_product_socle_le d hd).trans (he.trans heB))
    · exact (hsub _).trans ((gWith_higherProjectiveSocleWithRankTwoQuotient_le hd).trans (he.trans heB))
    · exact (hsub _).trans ((gWith_higherProjectiveDiagonalType_le_sq d).trans (hdB.trans hfact))
    · exact (hsub _).trans ((gWith_higherProjectiveSpecialLinearProduct_le hd).trans (he.trans heB))
    · exact (hsub _).trans ((gWith_highRankOddProjectiveSymplecticType_le_sq d).trans (hdB.trans hfact))
  have hrow := Higman.gWith_le_sum_of_order_cover (fun i E => solvableRadical E = ⊥ ∧ P i E)
    (n := d) (P := fun E => solvableRadical E = ⊥ ∧ HasEventualLightTerminal a m E) (by
      rintro E _ ⟨hR, i, hi⟩
      exact ⟨i, hR, hi⟩)
  calc
    _ ≤ _ := hrow
    _ ≤ ∑ _ : Fin 11, 2 ^ b * chiefFactorEnvelope d := sum_le_sum fun i _ => hcost i
    _ = 11 * (2 ^ b * chiefFactorEnvelope d) := by simp
    _ ≤ 2 ^ 4 * (2 ^ b * chiefFactorEnvelope d) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      rw [← Nat.mul_assoc, ← pow_add]
      congr 2
      dsimp [b, eventualLightSocleBits]
      omega

theorem eventually_mul_sum_light_six_factor_le (a : ℕ → ℕ → ℕ) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn (HasEventualLightTerminal (a m) m)) n) ≤ g (2 ^ m) := by
  filter_upwards [eventually_ge_atTop 256, eventually_ge_atTop (4 * L)] with m hm hL
  apply mul_sum_light_six_factor_le (a m) hm
  exact (Nat.lt_two_pow_self (n := L)).le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

end Erdos1160
