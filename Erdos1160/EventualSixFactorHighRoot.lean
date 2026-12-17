module

public import Erdos1160.EventualSixFactorHigh
public import Erdos1160.EventualSixFactorLight
import all Erdos1160.StrictHighSixFactorRemainder
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.SolvableRadicalQuotient

/-! # Additional high terminal classes at the actual cubic core cutoff -/

@[expose] public section

open Filter Finset

namespace Erdos1160

private theorem highRowCount_of_balanced_terminal (P : FiniteGrp.{0} → Prop)
    (hP : ∀ D E : FiniteGrp.{0}, (D ≃* E) → (P D ↔ P E))
    (hroot : ∀ d, 0 < d → gWith P d ≤ chiefFactorEnvelope d)
    (hbal : ∀ D : FiniteGrp.{0}, P D → BinaryPartAtMostOddSquare (Nat.card D))
    {M C L m : ℕ} (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hb : L * C ≤ 2 ^ m) :
    HighRowCount L m (fun _ => HasSolvableRadicalQuotientIn P) := by
  have hcount (b d : ℕ) (hd : 0 < d) :
      gWith (fun D => solvableRadical D = ⊥ ∧ P D) d ≤ 2 ^ b * chiefFactorEnvelope d :=
    (Higman.gWith_le_of_order_cover (P := fun D => solvableRadical D = ⊥ ∧ P D) (Q := P) fun _ _ h => h.2).trans
      ((hroot d hd).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)))
  have hrow (n : ℕ) : gWith (HasSolvableRadicalQuotientIn P) n ≤ gWith (HasSmallCoreWithRadicalQuotientIn P n) n := by
    apply Higman.gWith_le_of_order_cover (P := HasSolvableRadicalQuotientIn P) (Q := HasSmallCoreWithRadicalQuotientIn P n)
    intro G hG h
    change HasSmallBinaryCoreQuotientAt n G ∧ HasSolvableRadicalQuotientIn P G
    refine ⟨?_, h⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let T : Sylow 2 G := default
    let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
    apply hasSmallBinaryCoreQuotientAt_of_radical_quotient (hG ▸ Nat.card_pos) hG T
    rw [Nat.card_congr (quotientSolvableRadicalEquiv T.normalCore).toEquiv]
    exact hbal (FiniteGrp.of (G ⧸ solvableRadical G)) h
  exact (Nat.mul_le_mul_left L (sum_le_sum fun n _ => hrow n)).trans
    (mul_sum_high_socle_excess_le (fun _ => P) (fun _ => hP) hcount hpower hM hb)

def eventualHighSixFactorClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  highBinaryHeavySixFactorClass a m n G ∨
    HasBoundedCoreWithRadicalQuotientIn (HasAffordableRadicalFreeOrder (highSocleExcessBits (n.factorization 2) m))
      (highSocleCoreCutoff (n.factorization 2) m) G ∨
    HasBoundedCoreWithRadicalQuotientIn (HasLowCostSocleProfileWith
      (fun r => gWith (fun D => IsSimpleGroup D ∧ ¬ IsMulCommutative D) r) (highSocleExcessBits (n.factorization 2) m))
      (highSocleCoreCutoff (n.factorization 2) m) G ∨
    HasSolvableRadicalQuotientIn IsHigherProjectiveSpecialLinearProduct G ∨
    HasSolvableRadicalQuotientIn IsHighRankOddProjectiveSymplecticType G

theorem eventually_mul_sum_high_six_factor_root_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (a : ℕ → ℕ → ℕ) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with
      165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (eventualHighSixFactorClass (a m) m n) n) ≤ g (2 ^ m) := by
  filter_upwards [eventually_mul_sum_high_six_factor_le hpower a (2 * L), eventually_ge_atTop (7 * M),
    eventually_ge_atTop (16 * L * C)] with m hold hM hC
  have hcut : M ≤ max 417 (5 * m / 7 + 2) := le_trans (by omega : M ≤ 5 * m / 7 + 2) (le_max_right _ _)
  have hb := hC.trans (Nat.lt_two_pow_self (n := m)).le
  change HighRowCount L m (eventualHighSixFactorClass (a m) m)
  apply highRowCount_or hold
  apply highRowCount_or
  · apply mul_sum_high_socle_excess_le_of_core_cutoff _ hasAffordableRadicalFreeOrder_mulEquiv_iff
      (fun b d _ => gWith_affordable_radical_free_order_le b d) hpower hcut _ (fun _ _ _ => le_rfl)
    simp only [Nat.mul_assoc] at hb ⊢
    omega
  · apply highRowCount_or
    · apply mul_sum_high_socle_excess_le_of_core_cutoff _ (hasLowCostSocleProfileWith_mulEquiv_iff _)
        (gWith_low_cost_radical_free_le_with _ (fun _ => le_rfl)) hpower hcut _ (fun _ _ _ => le_rfl)
      simp only [Nat.mul_assoc] at hb ⊢
      omega
    · apply highRowCount_or
      · apply highRowCount_of_balanced_terminal _ isHigherProjectiveSpecialLinearProduct_mulEquiv_iff
          (fun d hd => (gWith_higherProjectiveSpecialLinearProduct_le hd).trans (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d)))
          (fun _ => binaryPartAtMostOddSquare_higherProjectiveSpecialLinearProduct) hpower hcut
        simp only [Nat.mul_assoc] at hb ⊢
        omega
      · have hroot (d : ℕ) (hd : 0 < d) : gWith IsHighRankOddProjectiveSymplecticType d ≤ chiefFactorEnvelope d := by
          apply (gWith_highRankOddProjectiveSymplecticType_le_sq d).trans
          by_cases h : d = 1
          · subst d
            simpa only [one_pow] using (show 1 ≤ chiefFactorEnvelope 1 by have := chiefFactorEnvelope_pos (by decide : 0 < 1); omega)
          · have hw : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
            exact (Nat.pow_le_pow_right hd (by omega : 2 ≤ 2 * d.primeFactorsList.length)).trans
              (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d))
        apply highRowCount_of_balanced_terminal _ isHighRankOddProjectiveSymplecticType_mulEquiv_iff hroot
          (fun _ => binaryPartAtMostOddSquare_highRankOddProjectiveSymplectic) hpower hcut
        simp only [Nat.mul_assoc] at hb ⊢
        omega

end Erdos1160
