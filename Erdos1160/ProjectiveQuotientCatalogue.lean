module

public import Erdos1160.CombinedSocleRemainder
public import Erdos1160.ProjectiveLinearTwoOrder
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# Counting radical quotients by projective representations over residue rings
-/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

/-- The target of dimension r+1 and modulus q+1, both positive. -/
abbrev residueProjectiveTarget (q r : ℕ) : FiniteGrp.{0} :=
  FiniteGrp.of PSL(r+1, ZMod (q+1))

/-- A faithful projective representation with both parameters at most the group order
and target order at most its square. -/
def HasSmallProjectiveRepresentation (E : FiniteGrp.{0}) : Prop :=
  ∃ q r : ℕ, q < Nat.card E ∧ r < Nat.card E ∧
    Nat.card (residueProjectiveTarget q r) ≤ (Nat.card E)^2 ∧
    ∃ f : E →* residueProjectiveTarget q r, Function.Injective f

theorem hasSmallProjectiveRepresentation_mulEquiv_iff (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasSmallProjectiveRepresentation E ↔ HasSmallProjectiveRepresentation F := by
  have transport {A B : FiniteGrp.{0}} (u : A ≃* B) :
      HasSmallProjectiveRepresentation A → HasSmallProjectiveRepresentation B := by
    rintro ⟨q, r, hq, hr, hT, f, hf⟩
    exact ⟨q, r, (Nat.card_congr u.toEquiv) ▸ hq, (Nat.card_congr u.toEquiv) ▸ hr,
      (Nat.card_congr u.toEquiv) ▸ hT, f.comp u.symm.toMonoidHom, hf.comp u.symm.injective⟩
  exact ⟨transport e, transport e.symm⟩

/-- There are at most d² targets, each supplying at most (d²)^Ω(d) generating tuples. -/
theorem gWith_small_projective_representation_le (d : ℕ) :
    gWith HasSmallProjectiveRepresentation d ≤ d^2 * (d^2)^d.primeFactorsList.length := by
  classical
  let I := {i : Fin d × Fin d //
    Nat.card (residueProjectiveTarget i.1.val i.2.val) ≤ d^2}
  let A (i : I) := residueProjectiveTarget i.val.1.val i.val.2.val
  have hc : Fintype.card I ≤ d^2 := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin d × Fin d) Subtype.val_injective
    exact h.trans_eq (by simp [pow_two])
  calc
    _ ≤ ∑ i, Nat.card (A i) ^ d.primeFactorsList.length := by
      apply gWith_le_sum_target_tuples_of_catalogue A
      rintro G hG ⟨q, r, hq, hr, hT, f, hf⟩
      exact ⟨⟨(⟨q, hG ▸ hq⟩, ⟨r, hG ▸ hr⟩), hG ▸ hT⟩, f, hf⟩
    _ ≤ ∑ _ : I, (d^2)^d.primeFactorsList.length :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left i.property _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((d^2)^d.primeFactorsList.length) hc

/-- The whole catalogue fits the one-part-in-256 binary-light share from exponent 256. -/
theorem mul_sum_binary_light_small_projective_representation_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasSolvableRadicalQuotientIn HasSmallProjectiveRepresentation) n) ≤ g (2^m) := by
  have hb : 135*(2*m+2) + 240*m^2 + 240*m + 1080 ≤ m^3 := by
    nlinarith only [Nat.mul_le_mul_right (m^2) hm, Nat.mul_le_mul_right m hm, hm]
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm hb
    HasSmallProjectiveRepresentation hasSmallProjectiveRepresentation_mulEquiv_iff
  intro n hn hnm _ _ d hd
  have hdle := (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans hnm.le
  have hen : (d^2)^d.primeFactorsList.length ≤ chiefFactorEnvelope d := by
    rw [← pow_mul]
    unfold chiefFactorEnvelope
    have hw : 0 < chiefFactorWeight d := prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d^(2*d.primeFactorsList.length)) hw
  calc
    _ ≤ gWith HasSmallProjectiveRepresentation d :=
      Higman.gWith_le_of_order_cover fun _ _ h => h.2
    _ ≤ _ := (gWith_small_projective_representation_le d).trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_left hdle 2).trans_eq (by rw [← pow_mul, Nat.mul_comm m 2])) hen)

private theorem prime_le_card_psl_two {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    p ≤ Nat.card (PSL(2, ZMod p)) := by
  have hcard := card_projective_linear_two_mul_denominator (ZMod p)
  rw [Nat.card_zmod] at hcard
  have hpow : 25 ≤ p^2 := Nat.pow_le_pow_left hp 2
  have hlo := Nat.mul_le_mul_left p (show 2 ≤ p^2-1 by omega)
  have hhi := Nat.mul_le_mul_left (Nat.card (PSL(2, ZMod p))) (show 1+p%2 ≤ 2 by omega)
  omega

/-- The natural model counts every projective special linear group of dimension two
over a prime field of size at least five. -/
theorem hasSmallProjectiveRepresentation_psl_two {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    HasSmallProjectiveRepresentation (FiniteGrp.of (PSL(2, ZMod p))) := by
  let d := Nat.card (PSL(2, ZMod p))
  have hle : p ≤ d := prime_le_card_psl_two hp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  exact ⟨q, 1, by change q < d; omega, by change 1 < d; omega,
    by change d ≤ d^2; nlinarith only [hle, hp, Nat.mul_le_mul_left d (show 1 ≤ d by omega)],
    MonoidHom.id _, Function.injective_id⟩

/-- Simple groups in the catalogue have unbounded orders. -/
theorem exists_large_simple_small_projective_representation (B : ℕ) :
    ∃ S : FiniteGrp.{0}, B < Nat.card S ∧ IsSimpleGroup S ∧ HasSmallProjectiveRepresentation S := by
  obtain ⟨p, hbound, hprime⟩ := Nat.exists_infinite_primes (max (B+1) 5)
  let : Fact p.Prime := ⟨hprime⟩
  have hp : 5 ≤ p := by omega
  let S := FiniteGrp.of (PSL(2, ZMod p))
  have hle : p ≤ Nat.card S := prime_le_card_psl_two hp
  exact ⟨S, by omega, Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega),
    hasSmallProjectiveRepresentation_psl_two hp⟩

end Erdos1160
