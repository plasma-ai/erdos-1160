module

public import Erdos1160.FivePrimeFactorSocleMass
public import Erdos1160.BinaryHeavyProductSocle
public import Erdos1160.HighSocleExcessTail
import Erdos1160.AlternatingSimpleBinaryFactor
import all Erdos1160.AlternatingProjectiveProductSocle
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.BinaryLightChiefFactorTail
import Erdos1160.SolvableRadicalQuotient
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Arbitrary radical and outer extensions of five-factor, alternating and projective simple socles -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Every factor has an alternating or degree-two projective model, or at most five prime factors. -/
def IsFiveFactorOrClassicalSocleFactor (S : FiniteGrp.{0}) : Prop :=
  IsAlternatingOrProjectiveTwoFactor S ∨
    IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧ (Nat.card S).primeFactorsList.length ≤ 5

private theorem fiveFactorOrClassical_simple {S : FiniteGrp.{0}} (h : IsFiveFactorOrClassicalSocleFactor S) : IsSimpleGroup S := by
  rcases h with ⟨_, ha | hp⟩ | h
  · exact isSimpleGroup_of_alternating_simple_type ha
  · exact isSimpleGroup_of_projective_linear_two_type hp
  · exact h.1

private theorem fiveFactorOrClassical_nonabelian {S : FiniteGrp.{0}} (h : IsFiveFactorOrClassicalSocleFactor S) : ¬ IsMulCommutative S := by
  rcases h with h | h
  · exact h.1
  · exact h.2.1

private theorem fiveFactorOrClassical_bounds {S : FiniteGrp.{0}} (h : IsFiveFactorOrClassicalSocleFactor S) :
    Nat.card (OuterAutomorphismGroup S) ≤ (Nat.card S) ^ 2 ∧
      2 * ordProj[2] (Nat.card S) * ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S) ^ 2 := by
  rcases h with ⟨_, ha | hp⟩ | ⟨hs, hn, hw⟩
  · exact ⟨card_outer_le_sq_of_alternating_simple_type ha, binary_factor_of_alternating_simple_type ha⟩
  · have hsize : Nat.card S ≤ Nat.card S ^ 2 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.card_pos (α := S)) (by decide : 1 ≤ 2))
    exact ⟨(outer_bounds_of_projective_linear_two_type hp).1.trans hsize, (outer_bounds_of_projective_linear_two_type hp).2⟩
  · let : IsSimpleGroup S := hs
    exact simple_factor_bounds_of_factor_length_le_five S hn hw

theorem gWith_fiveFactorOrClassical_simple_le (d : ℕ) :
    gWith IsFiveFactorOrClassicalSocleFactor d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  by_cases hw : d.primeFactorsList.length ≤ 5
  · have hcover : gWith IsFiveFactorOrClassicalSocleFactor d ≤ gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d :=
      Higman.gWith_le_of_order_cover fun _ _ h => ⟨fiveFactorOrClassical_simple h, fiveFactorOrClassical_nonabelian h⟩
    apply hcover.trans
    by_cases hd : d = 0
    · subst d
      simpa using simple_type_census_of_factor_length_le_four (d := 0) (by simp)
    by_cases hw4 : d.primeFactorsList.length ≤ 4
    · exact (simple_type_census_of_factor_length_le_four hw4).trans (Nat.one_le_pow _ _ (by omega))
    exact (simple_type_census_of_factor_length_five (by omega : d.primeFactorsList.length = 5)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · apply le_trans _ (alternating_or_projective_two_census d)
    apply Higman.gWith_le_of_order_cover
    rintro S hS (h | ⟨_, _, hlen⟩)
    · exact h
    · exact (hw (hS ▸ hlen)).elim

private def HasFiveFactorOrClassicalProfile (G : FiniteGrp.{0}) : Prop :=
  ∃ k, ∃ s : Fin (k + 1) → ℕ, HasProductSocleProfile IsFiveFactorOrClassicalSocleFactor s G

/-- All repetitions, cross-family products and actual radical-free outer extensions are included. -/
def HasFiveFactorOrClassicalProductSocle (D : FiniteGrp.{0}) : Prop :=
  ∃ G : FiniteGrp.{0}, Nonempty (D ≃* G) ∧
    ∃ k, ∃ s : Fin (k + 1) → ℕ, HasProductSocleProfile IsFiveFactorOrClassicalSocleFactor s G

theorem hasFiveFactorOrClassicalProductSocle_mulEquiv_iff (D E : FiniteGrp.{0}) (e : D ≃* E) :
    HasFiveFactorOrClassicalProductSocle D ↔ HasFiveFactorOrClassicalProductSocle E := by
  constructor
  · rintro ⟨G, ⟨g⟩, h⟩
    exact ⟨G, ⟨e.symm.trans g⟩, h⟩
  · rintro ⟨G, ⟨g⟩, h⟩
    exact ⟨G, ⟨e.trans g⟩, h⟩

theorem gWith_fiveFactorOrClassical_product_socle_le (d : ℕ) (hd : 0 < d) :
    gWith HasFiveFactorOrClassicalProductSocle d ≤ d ^ (2 * d.primeFactorsList.length) := by
  have hsub : classesWith HasFiveFactorOrClassicalProductSocle d ⊆ classesWith HasFiveFactorOrClassicalProfile d := by
    rintro _ ⟨E, ⟨hE, G, ⟨u⟩, h⟩, rfl⟩
    exact ⟨G, ⟨(Nat.card_congr u.toEquiv).symm.trans hE, h⟩, ((cls_eq_iff E G).mpr ⟨u⟩).symm⟩
  apply (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
  by_cases h1 : d = 1
  · subst d
    have h : gWith HasFiveFactorOrClassicalProfile 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono (fun _ he => he.1)) (classes_finite 1)
    simpa only [gWith, g_one, one_pow] using h
  apply gWith_le_of_simple_socle_type_census (by omega : 1 < d)
    (fun _ h => fiveFactorOrClassical_simple h) (fun _ h => fiveFactorOrClassical_nonabelian h)
    (fun _ h => (fiveFactorOrClassical_bounds h).1) gWith_fiveFactorOrClassical_simple_le
  rintro G hG ⟨k, s, F, hF, hrad, ⟨e⟩⟩
  have hcard : Nat.card (socle G) = ∏ i, s i := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    exact prod_congr rfl fun i _ => (hF i).1
  have hdv : (∏ i, s i) ∣ d := hG ▸ hcard ▸ (socle G).card_subgroup_dvd_card
  refine ⟨k + 1, s, by omega, ?_, hdv, F, hF, hrad, ⟨e⟩⟩
  intro i
  exact ⟨(hF i).1 ▸ Nat.card_pos, Nat.le_of_dvd hd ((dvd_prod_of_mem s (mem_univ i)).trans hdv)⟩

theorem binaryPartAtMostOddSquare_fiveFactorOrClassicalProductSocle (D : FiniteGrp.{0})
    (h : HasFiveFactorOrClassicalProductSocle D) : BinaryPartAtMostOddSquare (Nat.card D) := by
  classical
  obtain ⟨G, ⟨e⟩, k, s, F, hF, hprofile⟩ := h
  let S (i : Fin (k + 1)) : Type := F i
  let : ∀ i, IsSimpleGroup (S i) := fun i => fiveFactorOrClassical_simple (hF i).2
  rw [Nat.card_congr e.toEquiv]
  exact binaryPartAtMostOddSquare_of_fixed_product_socle S (fun i => fiveFactorOrClassical_nonabelian (hF i).2)
    (fun i => (fiveFactorOrClassical_bounds (hF i).2).2) G hprofile

private theorem fiveFactorOrClassical_root_le (d : ℕ) (hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasFiveFactorOrClassicalProductSocle E) d ≤ chiefFactorEnvelope d :=
  (Higman.gWith_le_of_order_cover (Q := HasFiveFactorOrClassicalProductSocle) fun _ _ h => h.2).trans
    ((gWith_fiveFactorOrClassical_product_socle_le d hd).trans (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d)))

theorem gWith_fiveFactorOrClassical_radical_quotient_le (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle) n ≤ n * chiefFactorEnvelope n := by
  simpa only [pow_zero, one_mul] using
    (gWith_radical_quotient_le_with_terminal_excess _ hasFiveFactorOrClassicalProductSocle_mulEquiv_iff 0
      (fun d hd => by simpa only [pow_zero, one_mul] using fiveFactorOrClassical_root_le d hd) n hn)

set_option maxHeartbeats 800000 in
theorem mul_sum_high_fiveFactorOrClassical_radical_quotients_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle) n) ≤ g (2 ^ m) := by
  refine le_trans (Nat.mul_le_mul_left L (sum_le_sum ?_)) (mul_sum_high_socle_excess_le
    (fun _ => HasFiveFactorOrClassicalProductSocle) (fun _ => hasFiveFactorOrClassicalProductSocle_mulEquiv_iff)
    (fun b d hd => (fiveFactorOrClassical_root_le d hd).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b))) hpower hM hbudget)
  intro n _
  apply Higman.gWith_le_of_order_cover
  intro G hG h
  change HasSmallBinaryCoreQuotientAt n G ∧ HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle G
  refine ⟨?_, h⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 G := default
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  apply hasSmallBinaryCoreQuotientAt_of_radical_quotient (hG ▸ Nat.card_pos) hG T
  rw [Nat.card_congr (quotientSolvableRadicalEquiv T.normalCore).toEquiv]
  exact binaryPartAtMostOddSquare_fiveFactorOrClassicalProductSocle _ h

theorem mul_sum_binary_light_fiveFactorOrClassical_radical_quotients_le {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle) n) ≤ g (2 ^ m) :=
  mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm _ fun n hn _ _ _ => gWith_fiveFactorOrClassical_radical_quotient_le n hn

end Erdos1160

/-- info: 'Erdos1160.mul_sum_high_fiveFactorOrClassical_radical_quotients_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_high_fiveFactorOrClassical_radical_quotients_le
