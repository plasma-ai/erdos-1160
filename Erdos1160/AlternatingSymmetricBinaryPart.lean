module

public import Erdos1160.OddParts
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Binary and odd parts of symmetric and alternating group orders
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem four_pow_le_factorial_of_nine_le {d : ℕ} (hd : 9 ≤ d) :
    4 ^ d ≤ d.factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (d + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- For every degree at least five, the binary part of the factorial is
at most its odd part. -/
theorem factorial_binary_part_le_oddPart {d : ℕ} (hd : 5 ≤ d) :
    2 ^ d.factorial.factorization 2 ≤ oddPart d.factorial := by
  by_cases hlarge : 9 ≤ d
  · have hv : d.factorial.factorization 2 ≤ d := by
      simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two d
    have htwo : (2 : ℕ) ^ d.factorial.factorization 2 ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by decide) hv
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ d.factorial.factorization 2) _ (by positivity)
    rw [two_pow_mul_oddPart]
    calc
      _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul htwo htwo
      _ = 4 ^ d := (mul_pow (2 : ℕ) 2 d).symm
      _ ≤ d.factorial := four_pow_le_factorial_of_nine_le hlarge
  · have hsmall : d ≤ 8 := by omega
    interval_cases d <;> decide +kernel

/-- The odd part of the symmetric group order dominates its binary part. -/
theorem symmetric_card_binary_part_le_oddPart {d : ℕ} (hd : 5 ≤ d) :
    let s := Nat.card (Equiv.Perm (Fin d))
    2 ^ s.factorization 2 ≤ oddPart s := by
  simpa only [Nat.card_perm, Nat.card_fin] using factorial_binary_part_le_oddPart hd

/-- Passing to the alternating subgroup halves the binary part and
preserves the odd part. -/
theorem twice_alternating_card_binary_part_le_oddPart {d : ℕ} (hd : 5 ≤ d) :
    let a := Nat.card (alternatingGroup (Fin d))
    2 * 2 ^ a.factorization 2 ≤ oddPart a := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let a := Nat.card (alternatingGroup (Fin d))
  have ha : 0 < a := Nat.card_pos
  have hcard : 2 * a = d.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using
      (two_mul_nat_card_alternatingGroup (α := Fin d))
  have hbin : 2 ^ (2 * a).factorization 2 = 2 * 2 ^ a.factorization 2 := by
    rw [Nat.factorization_mul (by decide) ha.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, pow_add, pow_one]
  have hodd : oddPart (2 * a) = oddPart a := by
    simpa only [oddPart, pow_one] using Nat.ordCompl_self_pow_mul a 1 Nat.prime_two
  have hs := factorial_binary_part_le_oddPart hd
  rw [← hcard, hbin, hodd] at hs
  exact hs

theorem alternating_card_binary_part_le_oddPart {d : ℕ} (hd : 5 ≤ d) :
    let a := Nat.card (alternatingGroup (Fin d))
    2 ^ a.factorization 2 ≤ oddPart a := by
  have h := twice_alternating_card_binary_part_le_oddPart hd
  dsimp only at h ⊢
  omega

/-- In a presentation of the order as a binary power times an odd
integer, the linear bound controls the binary exponent directly. -/
theorem exponent_le_log2_of_binary_part_le_oddPart {n u q : ℕ}
    (hn : n = 2 ^ u * q) (hq : Odd q)
    (hb : 2 ^ n.factorization 2 ≤ oddPart n) : u ≤ q.log2 := by
  have hq0 : q ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hq
  have hodd : oddPart n = q := by
    rw [hn, oddPart, Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat]
  have hpow := two_pow_mul_oddPart n
  rw [hodd] at hb hpow
  have he : 2 ^ n.factorization 2 = 2 ^ u :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) (hpow.trans hn)
  exact (Nat.le_log2 hq0).mpr (he ▸ hb)

/-- A common factor in the odd-part bound for each order multiplies
across a product of positive orders. -/
theorem binary_part_product_le_oddPart_of_factors {ι : Type*} (I : Finset ι)
    (f : ι → ℕ) (c : ℕ) (hf : ∀ i ∈ I, 0 < f i)
    (hb : ∀ i ∈ I, c * 2 ^ (f i).factorization 2 ≤ oddPart (f i)) :
    c ^ I.card * 2 ^ (∏ i ∈ I, f i).factorization 2 ≤ oddPart (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [oddPart]
  | @insert i I hi ih =>
    have hfi := hf i (mem_insert_self i I)
    have hpos : ∀ j ∈ I, 0 < f j := fun j hj => hf j (mem_insert_of_mem hj)
    have hp : 0 < ∏ j ∈ I, f j := prod_pos hpos
    have hbin : 2 ^ (f i * ∏ j ∈ I, f j).factorization 2 =
        2 ^ (f i).factorization 2 * 2 ^ (∏ j ∈ I, f j).factorization 2 :=
      Nat.ordProj_mul 2 hfi.ne' hp.ne'
    have hodd : oddPart (f i * ∏ j ∈ I, f j) = oddPart (f i) * oddPart (∏ j ∈ I, f j) :=
      Nat.ordCompl_mul _ _ 2
    rw [card_insert_of_notMem hi, prod_insert hi, hbin, hodd, pow_succ]
    calc
      _ = (c * 2 ^ (f i).factorization 2) *
          (c ^ I.card * 2 ^ (∏ j ∈ I, f j).factorization 2) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (hb i (mem_insert_self i I))
        (ih hpos (fun j hj => hb j (mem_insert_of_mem hj)))

/-- A direct product of alternating simple groups has an extra factor
of two in the odd-part bound for every component. -/
theorem alternating_product_card_binary_part_le_oddPart {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i, 5 ≤ d i) :
    let a := Nat.card (∀ i, alternatingGroup (Fin (d i)))
    2 ^ Fintype.card ι * 2 ^ a.factorization 2 ≤ oddPart a := by
  classical
  dsimp only
  rw [Nat.card_pi]
  simpa only [card_univ] using binary_part_product_le_oddPart_of_factors univ
    (fun i => Nat.card (alternatingGroup (Fin (d i)))) 2 (fun _ _ => Nat.card_pos)
    (fun i _ => twice_alternating_card_binary_part_le_oddPart (hd i))

/-- A binary extension of an alternating product keeps the linear
bound when its index is at most one factor of two per component. -/
theorem binary_part_le_oddPart_of_alternating_product_index {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd : ∀ i, 5 ≤ d i) {n r : ℕ} (hr : r ≤ Fintype.card ι)
    (hn : n = 2 ^ r * Nat.card (∀ i, alternatingGroup (Fin (d i)))) :
    2 ^ n.factorization 2 ≤ oddPart n := by
  let a := Nat.card (∀ i, alternatingGroup (Fin (d i)))
  have ha : 0 < a := Nat.card_pos
  have hs := alternating_product_card_binary_part_le_oddPart d hd
  change 2 ^ Fintype.card ι * 2 ^ a.factorization 2 ≤ oddPart a at hs
  have hv : (2 ^ r * a).factorization 2 = r + a.factorization 2 := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) ha.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two]
  have ho : oddPart (2 ^ r * a) = oddPart a := Nat.ordCompl_self_pow_mul a r Nat.prime_two
  change n = 2 ^ r * a at hn
  rw [hn, hv, pow_add, ho]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)).trans hs

end Erdos1160

/-- info: 'Erdos1160.alternating_product_card_binary_part_le_oddPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.alternating_product_card_binary_part_le_oddPart
