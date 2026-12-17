module

public import Erdos1160.ProjectiveQuotientCatalogue
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.Nat.Factorization.PrimePow
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Projective representations over finite fields and residue rings
-/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

/-- The canonical coefficient field for the prime-power label q+2. -/
noncomputable abbrev projectiveCoefficientField (q : ℕ) :=
  let p := (q+2).minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  GaloisField p ((q+2).factorization p)

theorem card_projectiveCoefficientField {q : ℕ} (h : IsPrimePow (q+2)) :
    Nat.card (projectiveCoefficientField q) = q+2 := by
  let n := q+2
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by dsimp [n]; omega)
  let : Fact p.Prime := ⟨hp⟩
  have hpos := hp.factorization_pos_of_dvd (show n ≠ 0 by dsimp [n]; omega) (Nat.minFac_dvd n)
  exact (GaloisField.card p _ hpos.ne').trans h.minFac_pow_factorization_eq

noncomputable abbrev fieldProjectiveTarget (q r : ℕ) : FiniteGrp.{0} :=
  FiniteGrp.of PSL(r+1, projectiveCoefficientField q)

/-- A faithful representation over a canonical finite field, with dimension and
field size at most the group order and target order at most its square. -/
def HasSmallFieldProjectiveRepresentation (E : FiniteGrp.{0}) : Prop :=
  ∃ q r : ℕ, IsPrimePow (q+2) ∧ q+2 ≤ Nat.card E ∧ r < Nat.card E ∧
    Nat.card (fieldProjectiveTarget q r) ≤ (Nat.card E)^2 ∧
    ∃ f : E →* fieldProjectiveTarget q r, Function.Injective f

/-- The original residue-ring targets and the finite-field targets share one allowance. -/
def HasSmallResidueOrFieldProjectiveRepresentation (E : FiniteGrp.{0}) : Prop :=
  HasSmallProjectiveRepresentation E ∨ HasSmallFieldProjectiveRepresentation E

theorem hasSmallFieldProjectiveRepresentation_mulEquiv_iff (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasSmallFieldProjectiveRepresentation E ↔ HasSmallFieldProjectiveRepresentation F := by
  have transport {A B : FiniteGrp.{0}} (u : A ≃* B) :
      HasSmallFieldProjectiveRepresentation A → HasSmallFieldProjectiveRepresentation B := by
    rintro ⟨q, r, hp, hq, hr, hT, f, hf⟩
    exact ⟨q, r, hp, (Nat.card_congr u.toEquiv) ▸ hq, (Nat.card_congr u.toEquiv) ▸ hr,
      (Nat.card_congr u.toEquiv) ▸ hT, f.comp u.symm.toMonoidHom, hf.comp u.symm.injective⟩
  exact ⟨transport e, transport e.symm⟩

theorem hasSmallResidueOrFieldProjectiveRepresentation_mulEquiv_iff (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasSmallResidueOrFieldProjectiveRepresentation E ↔ HasSmallResidueOrFieldProjectiveRepresentation F :=
  or_congr (hasSmallProjectiveRepresentation_mulEquiv_iff E F e) (hasSmallFieldProjectiveRepresentation_mulEquiv_iff E F e)

/-- There is one finite-field target for each pair of field size and dimension. -/
theorem gWith_small_field_projective_representation_le (d : ℕ) :
    gWith HasSmallFieldProjectiveRepresentation d ≤ d^2 * (d^2)^d.primeFactorsList.length := by
  classical
  let I := {i : Fin d × Fin d // Nat.card (fieldProjectiveTarget i.1.val i.2.val) ≤ d^2}
  let A (i : I) := fieldProjectiveTarget i.val.1.val i.val.2.val
  have hc : Fintype.card I ≤ d^2 := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin d × Fin d) Subtype.val_injective
    exact h.trans_eq (by simp [pow_two])
  calc
    _ ≤ ∑ i, Nat.card (A i) ^ d.primeFactorsList.length := by
      apply gWith_le_sum_target_tuples_of_catalogue A
      rintro G hG ⟨q, r, _, hq, hr, hT, f, hf⟩
      exact ⟨⟨(⟨q, by omega⟩, ⟨r, hG ▸ hr⟩), hG ▸ hT⟩, f, hf⟩
    _ ≤ ∑ _ : I, (d^2)^d.primeFactorsList.length := sum_le_sum fun i _ => Nat.pow_le_pow_left i.property _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((d^2)^d.primeFactorsList.length) hc

theorem gWith_small_residue_or_field_projective_representation_le (d : ℕ) :
    gWith HasSmallResidueOrFieldProjectiveRepresentation d ≤ 2 * d^2 * (d^2)^d.primeFactorsList.length := by
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![HasSmallProjectiveRepresentation, HasSmallFieldProjectiveRepresentation]
  have hh := Higman.gWith_le_sum_of_order_cover X (n := d) (P := HasSmallResidueOrFieldProjectiveRepresentation) (by
    rintro G _ (ha | hb)
    · exact ⟨0, ha⟩
    · exact ⟨1, hb⟩)
  simp only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  have h₁ := gWith_small_projective_representation_le d
  have h₂ := gWith_small_field_projective_representation_le d
  rw [Nat.mul_assoc]
  omega

/-- The extra choice of coefficient ring costs one terminal bit, preserving the
one-part-in-256 estimate at every exponent from 256. -/
theorem mul_sum_binary_light_small_residue_or_field_projective_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation) n) ≤ g (2^m) := by
  have hb : 135*(2*m+1+2) + 240*m^2 + 240*m + 1080 ≤ m^3 := by
    nlinarith only [Nat.mul_le_mul_right (m^2) hm, Nat.mul_le_mul_right m hm, hm]
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm hb
    HasSmallResidueOrFieldProjectiveRepresentation hasSmallResidueOrFieldProjectiveRepresentation_mulEquiv_iff
  intro n hn hnm _ _ d hd
  have hdle := (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans hnm.le
  have hen : (d^2)^d.primeFactorsList.length ≤ chiefFactorEnvelope d := by
    rw [← pow_mul]
    unfold chiefFactorEnvelope
    have hw : 0 < chiefFactorWeight d := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d^(2*d.primeFactorsList.length)) hw
  have hsize : d^2 ≤ 2^(2*m) := (Nat.pow_le_pow_left hdle 2).trans_eq (by rw [← pow_mul, Nat.mul_comm m 2])
  calc
    _ ≤ gWith HasSmallResidueOrFieldProjectiveRepresentation d := Higman.gWith_le_of_order_cover fun _ _ h => h.2
    _ ≤ _ := (gWith_small_residue_or_field_projective_representation_le d).trans
      (Nat.mul_le_mul ((Nat.mul_le_mul_left 2 hsize).trans_eq (by rw [pow_succ, Nat.mul_comm])) hen)

end Erdos1160
