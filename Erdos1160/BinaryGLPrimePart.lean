module

public import Erdos1160.HigmanLinearAutOrder

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Multiplicity

/-!
# Odd prime parts of the binary general linear group
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

private theorem prime_dvd_two_pow_sub_one_iff {p e : ℕ} (he : 0 < e)
    (hpow : (2 : ℕ) ^ e ≡ 1 [MOD p])
    (hcheck : ∀ i : Fin e, (2 : ℕ) ^ (i : ℕ) ≡ 1 [MOD p] ↔ (i : ℕ) = 0)
    (j : ℕ) : p ∣ 2 ^ j - 1 ↔ e ∣ j := by
  have hmod : (2 : ℕ) ^ j ≡ 2 ^ (j % e) [MOD p] := by
    have hsplit : (2 : ℕ) ^ j = 2 ^ (j % e) * (2 ^ e) ^ (j / e) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hsplit]
    simpa only [one_pow, mul_one] using
      ((Nat.ModEq.refl ((2 : ℕ) ^ (j % e))).mul (hpow.pow (j / e)))
  rw [← Nat.modEq_iff_dvd' (Nat.two_pow_pos j), Nat.ModEq.comm]
  exact ⟨fun h => Nat.dvd_iff_mod_eq_zero.mpr
    ((hcheck ⟨j % e, Nat.mod_lt _ he⟩).mp (hmod.symm.trans h)),
    fun h => hmod.trans ((hcheck ⟨j % e, Nat.mod_lt _ he⟩).mpr (Nat.mod_eq_zero_of_dvd h))⟩

private theorem factorization_two_pow_period {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hpow : (2 : ℕ) ^ e ≡ 1 [MOD p])
    {k : ℕ} (hk : k ≠ 0) :
    (2 ^ (e * k) - 1).factorization p = (2 ^ e - 1).factorization p + k.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hpdiv : p ∣ 2 ^ e - 1 :=
    (Nat.modEq_iff_dvd' (Nat.two_pow_pos e)).mp hpow.symm
  have hpndiv : ¬p ∣ (2 : ℕ) ^ e := by
    intro h
    exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp (hp.dvd_of_dvd_pow h))
  have hgt : 1 < (2 : ℕ) ^ e := Nat.one_lt_pow he.ne' (by decide)
  have hv := padicValNat.pow_sub_pow (p := p) (x := 2 ^ e) (y := 1)
    (hp.odd_of_ne_two hp2) hgt hpdiv hpndiv hk
  rw [pow_mul, Nat.factorization_def _ hp, Nat.factorization_def k hp]
  rw [Nat.factorization_def (2 ^ e - 1) hp]
  simpa only [one_pow] using hv

private theorem sum_factorization_two_pow_sub_one_of_period {p e : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 1 < e) (hpow : (2 : ℕ) ^ e ≡ 1 [MOD p])
    (hcheck : ∀ i : Fin e, (2 : ℕ) ^ (i : ℕ) ≡ 1 [MOD p] ↔ (i : ℕ) = 0)
    (d : ℕ) :
    (∑ j ∈ range d, (2 ^ (j + 1) - 1).factorization p) =
      d / e * (2 ^ e - 1).factorization p + (d / e).factorial.factorization p := by
  have he0 : 0 < e := by omega
  have hmodone : 1 % e = 1 := Nat.mod_eq_of_lt he
  have hdivone : 1 / e = 0 := Nat.div_eq_of_lt he
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    have href : (d + 1) % e = (d % e + 1) % e := by rw [Nat.add_mod, hmodone]
    have hrem := Nat.mod_lt d he0
    by_cases hd : e ∣ d + 1
    · have hmul : e * ((d + 1) / e) = d + 1 := Nat.mul_div_cancel' hd
      have hne : (d + 1) / e ≠ 0 := by
        intro h
        simp [h] at hmul
      have hterm : (2 ^ (d + 1) - 1).factorization p =
          (2 ^ e - 1).factorization p + ((d + 1) / e).factorization p := by
        conv_lhs => rw [← hmul]
        exact factorization_two_pow_period hp hp2 he0 hpow hne
      have hle : e ≤ d % e + 1 := by
        by_contra! h
        have hzero := Nat.mod_eq_zero_of_dvd hd
        rw [href, Nat.mod_eq_of_lt h] at hzero
        omega
      have hdiv : (d + 1) / e = d / e + 1 := by
        simpa only [hdivone, add_zero] using
          (Nat.add_div_eq_of_le_mod_add_mod (a := d) (b := 1) (c := e) (by simpa [hmodone] using hle) he0)
      rw [hterm, hdiv, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.add_mul, one_mul]
      omega
    · have hlt : d % e + 1 < e := by
        by_contra! h
        have heq : d % e + 1 = e := by omega
        apply hd
        rw [Nat.dvd_iff_mod_eq_zero, href, heq, Nat.mod_self]
      have hdiv : (d + 1) / e = d / e := by
        simpa only [hdivone, add_zero] using
          (Nat.add_div_eq_of_add_mod_lt (a := d) (b := 1) (c := e) (by simpa [hmodone] using hlt))
      rw [Nat.factorization_eq_zero_of_not_dvd
        (mt (prime_dvd_two_pow_sub_one_iff he0 hpow hcheck (d + 1)).mp hd), add_zero, hdiv]

/-- The prime valuation of the binary linear group order from the order
of two modulo the prime and the first nonzero factor. -/
theorem factorization_glCard_odd_period_general {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 < e) (hpow : (2 : ℕ) ^ e ≡ 1 [MOD p])
    (hcheck : ∀ i : Fin e, (2 : ℕ) ^ (i : ℕ) ≡ 1 [MOD p] ↔ (i : ℕ) = 0)
    (d : ℕ) :
    (glCard d).factorization p =
      d / e * (2 ^ e - 1).factorization p + (d / e).factorial.factorization p := by
  unfold glCard
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => 2 ^ d - 2 ^ i) d]
  rw [Nat.factorization_prod_apply (fun i hi =>
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right (by decide) (mem_range.mp hi)))]
  have hsum : (∑ i ∈ range d, (2 ^ d - 2 ^ i).factorization p) =
      ∑ i ∈ range d, (2 ^ (i + 1) - 1).factorization p := by
    calc
      _ = ∑ i ∈ range d, (2 ^ d - 2 ^ (d - 1 - i)).factorization p :=
        (sum_range_reflect (fun i => ((2 : ℕ) ^ d - 2 ^ i).factorization p) d).symm
      _ = _ := sum_congr rfl ?_
    intro i hi
    have hid := mem_range.mp hi
    have hfactor : 2 ^ d - 2 ^ (d - 1 - i) =
        2 ^ (d - 1 - i) * (2 ^ (i + 1) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, show d - 1 - i + (i + 1) = d by omega]
    have hnot : ¬p ∣ 2 := fun h => hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h)
    rw [hfactor, Nat.factorization_mul (by positivity)
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by decide : 1 < (2 : ℕ)))),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, nsmul_zero, zero_add]
  rw [hsum, sum_factorization_two_pow_sub_one_of_period hp hp2 he hpow hcheck]

/-- When the first factor has prime valuation one, the general period
formula reduces to this simpler expression. -/
theorem factorization_glCard_odd_period {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 < e) (hpow : (2 : ℕ) ^ e ≡ 1 [MOD p])
    (hcheck : ∀ i : Fin e, (2 : ℕ) ^ (i : ℕ) ≡ 1 [MOD p] ↔ (i : ℕ) = 0)
    (hone : (2 ^ e - 1).factorization p = 1) (d : ℕ) :
    (glCard d).factorization p = d / e + (d / e).factorial.factorization p := by
  rw [factorization_glCard_odd_period_general hp hp2 he hpow hcheck d, hone, Nat.mul_one]

private theorem exists_two_pow_period {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ e : ℕ, 1 < e ∧ (2 : ℕ) ^ e ≡ 1 [MOD p] ∧
      ∀ i : Fin e, (2 : ℕ) ^ (i : ℕ) ≡ 1 [MOD p] ↔ (i : ℕ) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h))).symm
  let u := ZMod.unitOfCoprime 2 hcop
  have hw (j : ℕ) : (2 : ℕ) ^ j ≡ 1 [MOD p] ↔ u ^ j = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    constructor
    · intro h
      apply Units.ext
      simpa [u] using h
    · intro h
      simpa [u] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) h
  have hu : u ≠ 1 := by
    intro h
    have hm : (2 : ℕ) ≡ 1 [MOD p] := by simpa [h] using (hw 1).2 (by simp [h])
    exact hp.not_dvd_one ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hm.symm)
  have he : 1 < orderOf u := by
    have hpos := orderOf_pos u
    have hne : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu
    omega
  refine ⟨orderOf u, he, (hw _).2 (pow_orderOf_eq_one u), fun i => ?_⟩
  rw [hw, ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => (Nat.eq_zero_of_dvd_of_lt h i.isLt), fun h => h ▸ dvd_zero _⟩

/-- For every odd prime, the corresponding prime part of the binary general
linear group order is at most four to the dimension. -/
theorem odd_prime_part_glCard_le_four_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (d : ℕ) :
    p ^ (glCard d).factorization p ≤ 4 ^ d := by
  obtain ⟨e, he, hpow, hcheck⟩ := exists_two_pow_period hp hp2
  rw [factorization_glCard_odd_period_general hp hp2 he hpow hcheck d, pow_add, mul_comm (d / e), pow_mul]
  have hgt : 1 < (2 : ℕ) ^ e := Nat.one_lt_pow (by omega) (by decide)
  have hne : (2 : ℕ) ^ e - 1 ≠ 0 := by omega
  have hpbase : p ≤ (2 : ℕ) ^ e :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
      ((Nat.modEq_iff_dvd' hgt.le).mp hpow.symm)).trans (Nat.sub_le _ _)
  have hv : (d / e).factorial.factorization p ≤ d / e := by
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have h := Nat.mul_le_mul_right ((d / e).factorial.factorization p) hp1
    rw [one_mul, Nat.sub_one_mul_factorization_factorial hp] at h
    exact h.trans (Nat.sub_le _ _)
  have hbase : p ^ ((2 : ℕ) ^ e - 1).factorization p ≤ 2 ^ e :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd _ _)).trans (Nat.sub_le _ _)
  calc
    _ ≤ ((2 : ℕ) ^ e) ^ (d / e) * ((2 : ℕ) ^ e) ^ (d / e) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) ((Nat.pow_le_pow_right hp.pos hv).trans
        (Nat.pow_le_pow_left hpbase _))
    _ = (4 : ℕ) ^ (e * (d / e)) := by rw [← mul_pow, ← mul_pow, ← pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le d e)

private theorem factorization_glCard_le_half_of_period {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 3 ≤ e) (hpow : (2 : ℕ) ^ e ≡ 1 [MOD p])
    (hcheck : ∀ i : Fin e, (2 : ℕ) ^ (i : ℕ) ≡ 1 [MOD p] ↔ (i : ℕ) = 0)
    (hone : (2 ^ e - 1).factorization p = 1) (d : ℕ) :
    (glCard d).factorization p ≤ d / 2 := by
  rw [factorization_glCard_odd_period hp hp2 (by omega : 1 < e) hpow hcheck hone]
  have hprod := Nat.mul_le_mul_right (d / e) he
  have hde := Nat.mul_div_le d e
  have hf := Nat.sub_one_mul_factorization_factorial (n := d / e) hp
  have htwo : 2 ≤ p - 1 := by have := hp.two_le; omega
  have hv := Nat.mul_le_mul_right ((d / e).factorial.factorization p) htwo
  omega

/-- For the four small odd primes above three, the valuation of the binary
linear group order is at most half its dimension. -/
theorem factorization_glCard_small_prime_le {p : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) (d : ℕ) :
    (glCard d).factorization p ≤ d / 2 := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact factorization_glCard_le_half_of_period (e := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) d
  · exact factorization_glCard_le_half_of_period (e := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) d
  · exact factorization_glCard_le_half_of_period (e := 10) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) d
  · exact factorization_glCard_le_half_of_period (e := 12) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) d

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.factorization_glCard_small_prime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.factorization_glCard_small_prime_le

/-- info: 'Erdos1160.Higman.odd_prime_part_glCard_le_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.odd_prime_part_glCard_le_four_pow
