module

public import Erdos1160.FrattiniInvolutiveLiftCount
public import Erdos1160.FrattiniSylowThree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Sylow two-subgroups of automorphism groups of 2-groups
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The two-part of the binary linear group order comes from the factors `2^i`. -/
theorem factorization_glCard_two (d : ℕ) : (glCard d).factorization 2 = d * (d - 1) / 2 := by
  unfold glCard
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => 2 ^ d - 2 ^ i) d]
  rw [Nat.factorization_prod_apply (fun i hi =>
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right (by decide) (mem_range.mp hi))), ← sum_range_id]
  apply sum_congr rfl
  intro i hi
  have hid := mem_range.mp hi
  have hfactor : 2 ^ d - 2 ^ i = 2 ^ i * (2 ^ (d - i) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hid.le]
  have hk : 1 < 2 ^ (d - i) := Nat.one_lt_pow (by omega) (by decide)
  have heven : Even (2 ^ (d - i)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hodd : Odd (2 ^ (d - i) - 1) := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - 1, by omega⟩
  rw [hfactor, Nat.factorization_mul (by positivity) (Nat.sub_ne_zero_of_lt hk),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat, add_zero]

end Erdos1160.Higman

namespace Erdos1160

private theorem frattini_sylow_two_exponent_le {n d : ℕ} (hd : d ≤ n) :
    d * (d - 1) / 2 + d * (n - d) ≤ n ^ 2 / 2 := by
  let k := n - d
  have hnk : d + k = n := Nat.add_sub_of_le hd
  have hprod : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left _ (by omega)
  have hquad : d * (d - 1) + 2 * (d * k) ≤ n ^ 2 := by
    rw [← hnk]
    nlinarith only [hprod, sq_nonneg (k : ℤ)]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  change (d * (d - 1) / 2 + d * k) * 2 ≤ n ^ 2
  omega

/-- Every Sylow two-subgroup of the automorphism group of a finite group of
order `2 ^ n` has at most `2 ^ (n ^ 2 / 2)` elements. -/
theorem card_sylow_two_mulAut_le_of_card (P : Type*) [Group P] [Finite P] {n : ℕ}
    (hcard : Nat.card P = 2 ^ n) (R : Sylow 2 (MulAut P)) :
    Nat.card R ≤ 2 ^ (n ^ 2 / 2) := by
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  let f := frattiniQuotientMulAut P
  let d := Group.rank P
  have hdiv := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hcard] at hdiv
  have hd : d ≤ n := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  obtain ⟨S, hS⟩ := (R.isPGroup'.map f).exists_le_sylow
  let t : Set (MulAut (P ⧸ frattini P)) := S
  let j (r : R) : (f ⁻¹' t : Set (MulAut P)) :=
    ⟨r, hS (Subgroup.mem_map_of_mem f r.property)⟩
  have hj : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    have hv := congrArg (fun r : (f ⁻¹' t : Set (MulAut P)) => (r : MulAut P)) h
    exact hv
  have ht : Nat.card t = 2 ^ (d * (d - 1) / 2) := by
    change Nat.card S = _
    rw [S.card_eq_multiplicity, card_mulAut_frattini_quotient_eq_glCard hP,
      Higman.factorization_glCard_two]
  calc
    Nat.card R ≤ Nat.card (f ⁻¹' t : Set (MulAut P)) := Nat.card_le_card_of_injective j hj
    _ ≤ Nat.card t * 2 ^ (d * (n - d)) := card_preimage_frattiniQuotientMulAut_le P hP hcard t
    _ = 2 ^ (d * (d - 1) / 2 + d * (n - d)) := by rw [ht, ← pow_add]
    _ ≤ 2 ^ (n ^ 2 / 2) := Nat.pow_le_pow_right (by decide) (frattini_sylow_two_exponent_le hd)

end Erdos1160

/-- info: 'Erdos1160.Higman.factorization_glCard_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.factorization_glCard_two

/-- info: 'Erdos1160.card_sylow_two_mulAut_le_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_le_of_card
