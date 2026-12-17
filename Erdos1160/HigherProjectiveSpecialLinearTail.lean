module

public import Erdos1160.ProjectiveSpecialLinearBinarySquare
public import Erdos1160.HighSocleExcessTail
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.BinaryLightChiefFactorTail
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SolvableRadicalQuotient

/-! # Counts of arbitrary solvable-radical extensions of projective special linear groups -/

@[expose] public section

open scoped MatrixGroups
open Finset

namespace Erdos1160

/-- All projective special linear groups of dimension at least three over finite fields. -/
def IsHigherProjectiveSpecialLinearType (D : FiniteGrp.{0}) : Prop :=
  ∃ r q, 3 ≤ r ∧ 2 ≤ q ∧ IsProjectiveSpecialLinearModel r q D

private theorem isHigherProjectiveSpecialLinearType_of_mulEquiv {D E : FiniteGrp.{0}} (e : D ≃* E)
    (h : IsHigherProjectiveSpecialLinearType D) : IsHigherProjectiveSpecialLinearType E := by
  obtain ⟨r, q, hr, hq, F, f, hF, ⟨u⟩⟩ := h
  exact ⟨r, q, hr, hq, F, f, hF, ⟨u.trans e⟩⟩

theorem isHigherProjectiveSpecialLinearType_mulEquiv_iff (D E : FiniteGrp.{0}) (e : D ≃* E) :
    IsHigherProjectiveSpecialLinearType D ↔ IsHigherProjectiveSpecialLinearType E :=
  ⟨isHigherProjectiveSpecialLinearType_of_mulEquiv e, isHigherProjectiveSpecialLinearType_of_mulEquiv e.symm⟩

private theorem gWith_higherProjectiveSpecialLinear_root_le (d : ℕ) (hd : 0 < d) :
    gWith (fun D => solvableRadical D = ⊥ ∧ IsHigherProjectiveSpecialLinearType D) d ≤ chiefFactorEnvelope d := by
  calc
    _ ≤ gWith IsProjectiveSpecialLinearType d := by
      apply Higman.gWith_le_of_order_cover
      rintro _ _ ⟨_, r, q, hr, hq, hf⟩
      exact ⟨r, q, by omega, hq, hf⟩
    _ ≤ d ^ 2 := gWith_projectiveSpecialLinearType_le_sq d
    _ ≤ _ := by
      by_cases h : d = 1
      · subst d
        simpa only [one_pow] using (show 1 ≤ chiefFactorEnvelope 1 by have := chiefFactorEnvelope_pos (by decide : 0 < 1); omega)
      have hlen : 0 < d.primeFactorsList.length :=
        List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
      exact (Nat.pow_le_pow_right hd (by omega : 2 ≤ 2 * d.primeFactorsList.length)).trans
        (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d))

/-- The complete higher-dimensional terminal family satisfies the chief-factor bound after
arbitrary solvable-radical extensions. -/
theorem gWith_higherProjectiveSpecialLinear_radical_quotient_le_mul_chiefFactorEnvelope (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn IsHigherProjectiveSpecialLinearType) n ≤ n * chiefFactorEnvelope n := by
  simpa only [pow_zero, one_mul] using
    (gWith_radical_quotient_le_with_terminal_excess IsHigherProjectiveSpecialLinearType
      isHigherProjectiveSpecialLinearType_mulEquiv_iff 0
      (fun d hd => by simpa only [pow_zero, one_mul] using gWith_higherProjectiveSpecialLinear_root_le d hd) n hn)

/-- The terminal itself supplies the core cutoff whenever its dimension is at least three. -/
theorem hasSmallBinaryCoreQuotientAt_of_higherProjectiveSpecialLinear {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = n) (h : HasSolvableRadicalQuotientIn IsHigherProjectiveSpecialLinearType G) :
    HasSmallBinaryCoreQuotientAt n G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 G := default
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  apply hasSmallBinaryCoreQuotientAt_of_radical_quotient (hG ▸ Nat.card_pos) hG T
  rw [Nat.card_congr (quotientSolvableRadicalEquiv T.normalCore).toEquiv]
  obtain ⟨r, q, hr, hq, F, f, hF, ⟨e⟩⟩ := h
  let : Field F := f
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  change BinaryPartAtMostOddSquare (Nat.card (FiniteGrp.of (G ⧸ solvableRadical G)))
  rw [← Nat.card_congr e.toEquiv]
  exact binaryPartAtMostOddSquare_projectiveSpecialLinear r hr F

/-- The full higher-dimensional terminal family fits the high binary-heavy allowance. -/
theorem mul_sum_high_higherProjectiveSpecialLinear_radical_quotients_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn IsHigherProjectiveSpecialLinearType) n) ≤ g (2 ^ m) := by
  refine le_trans (Nat.mul_le_mul_left L (sum_le_sum ?_))
    (mul_sum_high_socle_excess_le (fun _ => IsHigherProjectiveSpecialLinearType)
      (fun _ => isHigherProjectiveSpecialLinearType_mulEquiv_iff)
      (fun b d hd => (gWith_higherProjectiveSpecialLinear_root_le d hd).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)))
      hpower hM hbudget)
  intro n _
  exact Higman.gWith_le_of_order_cover fun _ hG h => ⟨hasSmallBinaryCoreQuotientAt_of_higherProjectiveSpecialLinear hG h, h⟩

/-- The same terminal family fits the full binary-light range through the chief-factor bound. -/
theorem mul_sum_binary_light_higherProjectiveSpecialLinear_radical_quotients_le {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn IsHigherProjectiveSpecialLinearType) n) ≤ g (2 ^ m) :=
  mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm _ fun n hn _ _ _ =>
    gWith_higherProjectiveSpecialLinear_radical_quotient_le_mul_chiefFactorEnvelope n hn

end Erdos1160

/-- info: 'Erdos1160.mul_sum_high_higherProjectiveSpecialLinear_radical_quotients_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_high_higherProjectiveSpecialLinear_radical_quotients_le
