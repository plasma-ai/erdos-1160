module

public import Erdos1160.AlternatingProjectiveProductSocle
public import Erdos1160.FiniteFieldProjectiveCatalogue

/-!
# Binary-light radical quotients with projective representations or known simple factors
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Every group with this radical quotient is counted, with an unrestricted solvable radical. -/
theorem gWith_mixed_socle_radical_quotient_le_mul_chiefFactorEnvelope (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle) n ≤
      n * chiefFactorEnvelope n := by
  have hroot (d : ℕ) (hd : d ∈ n.divisors) :
      gWith (fun E => solvableRadical E = ⊥ ∧ HasAlternatingOrProjectiveProductSocle E) d ≤
        chiefFactorEnvelope d := by
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
    have h := gWith_alternating_or_projective_product_socle_le d hd0
    have hw : 0 < chiefFactorWeight d := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    calc
      _ ≤ gWith HasAlternatingOrProjectiveProductSocle d := Higman.gWith_le_of_order_cover fun _ _ h => h.2
      _ ≤ d ^ (2 * d.primeFactorsList.length) := h
      _ ≤ _ := by
        unfold chiefFactorEnvelope
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d ^ (2 * d.primeFactorsList.length)) hw
  calc
    _ ≤ ∑ d ∈ n.divisors, chiefFactorEnvelope d * chiefFactorEnvelope n / chiefFactorEnvelope d :=
      gWith_radical_quotient_in_le_sum_chiefFactorEnvelope HasAlternatingOrProjectiveProductSocle
        hasAlternatingOrProjectiveProductSocle_mulEquiv_iff chiefFactorEnvelope n hn hroot
    _ = ∑ _ ∈ n.divisors, chiefFactorEnvelope n := by
      refine sum_congr rfl fun d hd => ?_
      exact Nat.mul_div_cancel_left _ (chiefFactorEnvelope_pos (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn))
    _ = n.divisors.card * chiefFactorEnvelope n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

/-- The quotient has a small projective representation or its simple socle factors are alternating or PSL(2). -/
def HasProjectiveRepresentationOrProductSocle (E : FiniteGrp.{0}) : Prop :=
  HasSmallResidueOrFieldProjectiveRepresentation E ∨ HasAlternatingOrProjectiveProductSocle E

theorem hasProjectiveRepresentationOrProductSocle_mulEquiv_iff (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasProjectiveRepresentationOrProductSocle E ↔ HasProjectiveRepresentationOrProductSocle F :=
  or_congr (hasSmallResidueOrFieldProjectiveRepresentation_mulEquiv_iff E F e)
    (hasAlternatingOrProjectiveProductSocle_mulEquiv_iff E F e)

/-- The representation catalogue and the mixed product-socle census fit in four times the order-squared allowance. -/
theorem gWith_projective_representation_or_product_socle_le (d : ℕ) (hd : 0 < d) :
    gWith HasProjectiveRepresentationOrProductSocle d ≤ 4 * d ^ 2 * (d ^ 2) ^ d.primeFactorsList.length := by
  let X : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasSmallResidueOrFieldProjectiveRepresentation, HasAlternatingOrProjectiveProductSocle]
  have h := Higman.gWith_le_sum_of_order_cover X (n := d) (P := HasProjectiveRepresentationOrProductSocle) (by
    rintro E _ (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩)
  simp only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hmatrix := gWith_small_residue_or_field_projective_representation_le d
  have hsocle := gWith_alternating_or_projective_product_socle_le d hd
  rw [pow_mul] at hsocle
  let B := (d ^ 2) ^ d.primeFactorsList.length
  have hB : B ≤ d ^ 2 * B := by
    simpa only [one_mul] using Nat.mul_le_mul_right B (Nat.one_le_pow 2 d hd)
  change gWith HasAlternatingOrProjectiveProductSocle d ≤ B at hsocle
  change gWith HasSmallResidueOrFieldProjectiveRepresentation d ≤ 2 * d ^ 2 * B at hmatrix
  change _ ≤ 4 * d ^ 2 * B
  rw [Nat.mul_assoc] at hmatrix ⊢
  omega

/-- Lifting every allowed radical quotient uses one part in 256 throughout the binary-light range. -/
theorem mul_sum_binary_light_projective_representation_or_product_socle_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle) n) ≤ g (2 ^ m) := by
  have hb : 135 * (2 * m + 2 + 2) + 240 * m ^ 2 + 240 * m + 1080 ≤ m ^ 3 := by
    nlinarith only [Nat.mul_le_mul_right (m ^ 2) hm, Nat.mul_le_mul_right m hm, hm]
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm hb
    HasProjectiveRepresentationOrProductSocle hasProjectiveRepresentationOrProductSocle_mulEquiv_iff
  intro n hn hnm _ _ d hd
  have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
  have hdle := (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans hnm.le
  have hen : (d ^ 2) ^ d.primeFactorsList.length ≤ chiefFactorEnvelope d := by
    rw [← pow_mul]
    unfold chiefFactorEnvelope
    have hw : 0 < chiefFactorWeight d := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d ^ (2 * d.primeFactorsList.length)) hw
  have hsize : d ^ 2 ≤ 2 ^ (2 * m) := (Nat.pow_le_pow_left hdle 2).trans_eq (by rw [← pow_mul, Nat.mul_comm m 2])
  have hfour : 4 * d ^ 2 ≤ 2 ^ (2 * m + 2) := by
    calc
      _ ≤ 4 * 2 ^ (2 * m) := Nat.mul_le_mul_left _ hsize
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ gWith HasProjectiveRepresentationOrProductSocle d := Higman.gWith_le_of_order_cover fun _ _ h => h.2
    _ ≤ _ := (gWith_projective_representation_or_product_socle_le d hd0).trans (Nat.mul_le_mul hfour hen)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_light_projective_representation_or_product_socle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_light_projective_representation_or_product_socle_le
