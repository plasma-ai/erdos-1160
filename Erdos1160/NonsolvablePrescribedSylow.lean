module

public import Erdos1160.HigmanBound
public import Erdos1160.OddParts

import Erdos1160.NilpotentOddOrderBound
import Erdos1160.PowerMonotone
import Erdos1160.SmallValues

/-! # A large odd-part bound from prescribed Sylow counts -/

@[expose] public section

set_option autoImplicit false

open Filter Finset

namespace Erdos1160

/-- Prescribing the isomorphism type of every Sylow subgroup leaves a
quadratic cost in the binary logarithm of the order for nonsolvable groups. -/
def NonsolvablePrescribedSylowBound : Prop :=
  ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

private theorem sylow_product_two_pow_mul (a q : ℕ) (hq : Odd q) :
    (∏ p ∈ (2 ^ a * q).primeFactors, g (p ^ (2 ^ a * q).factorization p)) =
      g (2 ^ a) * ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) := by
  by_cases ha : a = 0
  · simp [ha, g_one]
  have hcop : (2 ^ a).Coprime q := (Nat.coprime_two_left.2 hq).pow_left a
  have hnot : 2 ∉ q.primeFactors := fun hp => hq.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  rw [hcop.primeFactors_mul, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hnot,
    Nat.factorization_mul_apply_of_coprime (p := 2) hcop,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hne : p ≠ 2 := fun he => hnot (he ▸ hp)
  rw [Nat.factorization_mul_apply_of_coprime hcop]
  simp [Nat.prime_two.factorization_pow, hne]

/-- The binary Sylow class count factors out of the product of Sylow class counts. -/
private theorem sylow_product_eq_binary_mul_odd {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, g (p ^ n.factorization p)) =
      g (2 ^ n.factorization 2) * ∏ p ∈ (oddPart n).primeFactors, g (p ^ (oddPart n).factorization p) := by
  simpa only [two_pow_mul_oddPart] using
    sylow_product_two_pow_mul (n.factorization 2) (oddPart n) (odd_oddPart hn)

/-- A binary exponent `a` and an odd logarithm bounded by `b` fit below the
Higman cubic at `m`, with a margin linear in `b`. -/
private theorem mixed_cubic_saving {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ m) :
    2 / 27 * m ^ 3 - 2 / 27 * a ^ 3 - b ^ 3 / 15 ≥ b * m ^ 2 / 135 := by
  have ham : a ≤ m := by linarith only [hb, hab]
  have hbm : b ≤ m := by linarith only [ha, hab]
  have hasq := pow_le_pow_left₀ ha ham 2
  have hbsq := pow_le_pow_left₀ hb hbm 2
  have hgap : b * m ^ 2 ≤ m ^ 3 - a ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg m),
      mul_le_mul_of_nonneg_left hasq ha]
  have hbcube : b ^ 3 ≤ b * m ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hbsq hb]
  linarith only [hgap, hbcube]

private theorem mixed_exponent_le_higman {a b m E D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ m) (hm : 7 ≤ m)
    (hE : E ≤ m) (hD : D ≤ m) (hdeficit : 135 * (E + 5) ≤ b) :
    m + 4 + (2 / 27 * a ^ 3 + D + b ^ 3 / 15 + E * (m + 1) ^ 2) ≤
      2 / 27 * m ^ 3 - 4 / 9 * m ^ 2 + 2 / 9 * m - 2 := by
  have hsave := mixed_cubic_saving ha hb hab
  have hcost : E * (m + 1) ^ 2 ≤ E * m ^ 2 + 3 * m ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hE (show 0 ≤ 2 * m + 1 by linarith),
      mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m - 1 by linarith)]
  have hbudget : (E + 5) * m ^ 2 ≤ b * m ^ 2 / 135 := by
    nlinarith only [mul_le_mul_of_nonneg_right hdeficit (sq_nonneg m)]
  have hlinear : 2 * m + 6 ≤ m ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ m - 4 by linarith) (show 0 ≤ m + 2 by linarith)]
  linarith only [hsave, hcost, hbudget, hlinear, hD, hm, sq_nonneg m]

/-- Doubling monotonicity absorbs the values below the effective dyadic
cutoff into a constant in the exponent. -/
private theorem dyadic_le_cubic_add {M C : ℕ} (hpower : PowerUpperBound M C) (a : ℕ) :
    (g (2 ^ a) : ℝ) ≤ (2 : ℝ) ^ (2 / 27 * (a : ℝ) ^ 3 + (C + g (2 ^ M) : ℕ)) := by
  let D := C + g (2 ^ M)
  have hD : (D : ℝ) ≤ (2 : ℝ) ^ (D : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast D.lt_two_pow_self.le
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  by_cases h : M ≤ a + 1
  · have hC : (C : ℝ) ≤ D := by exact_mod_cast Nat.le_add_right C (g (2 ^ M))
    have hJ : higmanExponent (a + 1) - a ≤ 2 / 27 * (a : ℝ) ^ 3 := by
      unfold higmanExponent
      push_cast
      nlinarith only [ha, sq_nonneg (a : ℝ)]
    calc
      _ ≤ (C : ℝ) * (2 : ℝ) ^ (higmanExponent (a + 1) - a) := hpower a h
      _ ≤ (2 : ℝ) ^ (D : ℝ) * (2 : ℝ) ^ (2 / 27 * (a : ℝ) ^ 3) :=
        mul_le_mul (hC.trans hD) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_comm]
  · have hsmall : g (2 ^ a) ≤ D := (g_pow_mono (r := a) (s := M) (by omega)).trans
      (Nat.le_add_left _ _)
    exact (show (g (2 ^ a) : ℝ) ≤ D by exact_mod_cast hsmall).trans
      (hD.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_add_of_nonneg_left (by positivity))))

/-- For sufficiently large odd part, a uniform prescribed-Sylow bound
pays for summation over all orders below `2^m`. -/
private theorem exists_odd_part_cutoff_of_nonsolvablePrescribedSylowBound {M C : ℕ}
    (hpower : PowerUpperBound M C) (hcounts : NonsolvablePrescribedSylowBound) :
    ∃ Q : ℕ, ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → n < 2 ^ m → Q < oddPart n →
      16 * 2 ^ m * gWith (fun G => ¬ Group.IsSolvable G) n ≤ g (2 ^ m) := by
  obtain ⟨E, hE⟩ := hcounts
  let B := 135 * (E + 5)
  let D := C + g (2 ^ M)
  refine ⟨2 ^ B, ?_⟩
  filter_upwards [eventually_ge_atTop (max 7 (max E D))] with m hm
  intro n hn hnm hqB
  let a := n.factorization 2
  let q := oddPart n
  let b := Real.logb 2 (q : ℝ)
  have hq : Odd q := odd_oddPart hn.ne'
  have hqpos : 0 < q := by obtain ⟨k, hk⟩ := hq; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ b := Real.logb_nonneg (by norm_num) (by exact_mod_cast hqpos)
  have hB : (B : ℝ) ≤ b := by
    have hpow : (2 : ℝ) ^ B ≤ (q : ℝ) := by exact_mod_cast hqB.le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hB' : 135 * ((E : ℝ) + 5) ≤ b := by simpa only [B, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat] using hB
  have hlogn : Real.logb 2 (n : ℝ) = (a : ℝ) + b := by
    have hf : (2 : ℝ) ^ a * (q : ℝ) = (n : ℝ) := by exact_mod_cast two_pow_mul_oddPart n
    calc
      _ = Real.logb 2 ((2 : ℝ) ^ a * (q : ℝ)) := congrArg (Real.logb 2) hf.symm
      _ = _ := by rw [Real.logb_mul (by positivity) hqR.ne', Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hab : (a : ℝ) + b ≤ m := by
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnm.le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hnR hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, hlogn] at hlog
  have hm7 : 7 ≤ m := (le_max_left _ _).trans hm
  have hmE : E ≤ m := (le_max_left E D).trans ((le_max_right 7 _).trans hm)
  have hmD : D ≤ m := (le_max_right E D).trans ((le_max_right 7 _).trans hm)
  let A := 2 / 27 * (a : ℝ) ^ 3 + D
  let O := b ^ 3 / 15
  let U := (E : ℝ) * ((m : ℝ) + 1) ^ 2
  have hcount : (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤
      (2 : ℝ) ^ (A + O + U) := by
    have h := hE n m hn hnm
    rw [sylow_product_eq_binary_mul_odd hn.ne'] at h
    have hcast : (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤
        (2 : ℝ) ^ U * ((g (2 ^ a) : ℝ) * ↑(∏ p ∈ q.primeFactors, g (p ^ q.factorization p))) := by
      dsimp [U]
      rw [show (E : ℝ) * ((m : ℝ) + 1) ^ 2 = (↑(E * (m + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
      exact_mod_cast h
    calc
      _ ≤ (2 : ℝ) ^ U * ((2 : ℝ) ^ A * (2 : ℝ) ^ O) := hcast.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (dyadic_le_cubic_add hpower a) (odd_sylow_product_le_log_cubic hq)
            (Nat.cast_nonneg _) (by positivity)) (by positivity))
      _ = _ := by rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), add_comm U]
  have hexponent : (m : ℝ) + 4 + (A + O + U) ≤ higmanExponent m := by
    have hm7R : (7 : ℝ) ≤ m := by exact_mod_cast hm7
    have hmER : (E : ℝ) ≤ m := by exact_mod_cast hmE
    have hmDR : (D : ℝ) ≤ m := by exact_mod_cast hmD
    have h := mixed_exponent_le_higman (show 0 ≤ (a : ℝ) by positivity) hb hab hm7R hmER hmDR hB'
    simpa only [A, O, U, higmanExponent, add_assoc] using h
  have hweight : (2 : ℝ) ^ ((m : ℝ) + 4) * (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤
      g (2 ^ m) := calc
    _ ≤ (2 : ℝ) ^ ((m : ℝ) + 4) * (2 : ℝ) ^ (A + O + U) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) + 4 + (A + O + U)) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent).trans (higman_lower_bound hm7)
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num, mul_comm ((2 : ℝ) ^ m)] at hweight
  exact_mod_cast hweight

/-- Every family of nonsolvable groups above the resulting odd-part cutoff
uses at most a sixteenth of the dyadic count. -/
theorem exists_odd_part_cutoff_sum_le_of_nonsolvablePrescribedSylowBound {M C : ℕ}
    (hpower : PowerUpperBound M C) (hcounts : NonsolvablePrescribedSylowBound) :
    ∃ Q : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ (S : Finset ℕ) (P : ℕ → FiniteGrp.{0} → Prop), S ⊆ Ico 1 (2 ^ m) →
        (∀ n ∈ S, ∀ G, P n G → Q < oddPart n ∧ ¬ Group.IsSolvable G) →
        16 * (∑ n ∈ S, gWith (P n) n) ≤ g (2 ^ m) := by
  obtain ⟨Q, hQ⟩ := exists_odd_part_cutoff_of_nonsolvablePrescribedSylowBound hpower hcounts
  refine ⟨Q, ?_⟩
  filter_upwards [hQ] with m hm
  intro S P hS hP
  have hcard : S.card ≤ 2 ^ m := (card_le_card hS).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, 16 * 2 ^ m * gWith (P n) n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      have hcount : gWith (P n) n ≤ gWith (fun G => Q < oddPart n ∧ ¬ Group.IsSolvable G) n := by
        apply Set.ncard_le_ncard _ (classesWith_finite _ n)
        rintro _ ⟨G, ⟨hG, hPG⟩, rfl⟩
        exact ⟨G, ⟨hG, hP n hn G hPG⟩, rfl⟩
      by_cases hq : Q < oddPart n
      · simp only [hq, true_and] at hcount
        exact (Nat.mul_le_mul_left _ hcount).trans
          (hm n (mem_Ico.mp (hS hn)).1 (mem_Ico.mp (hS hn)).2 hq)
      · have hzero : gWith (P n) n = 0 := by
          apply Nat.eq_zero_of_le_zero
          simpa [gWith, hq] using hcount
        simp [hzero]
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_sum_le_of_nonsolvablePrescribedSylowBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_sum_le_of_nonsolvablePrescribedSylowBound
