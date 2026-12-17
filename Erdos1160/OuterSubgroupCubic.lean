module

public import Erdos1160.FixedProductSocleCount
public import Erdos1160.SolvableChiefCubic
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import all Erdos1160.OddOrderRecurrence

/-!
# An outer subgroup bound for a product of simple groups

Let `x` and `y` be the binary logarithms of the socle order and index.
For `k` factors of order at least 32 we have `5k ≤ x`. If each factor has
at most as many outer automorphisms as elements, the product has at most
`2^(x + k(k-1)/2)` outer automorphisms. A subgroup of order `2^y` needs
at most `y` generators. The resulting exponent is at most the chief factor
cubic minus two. For a single factor the inequality follows by completing
squares. Two or more factors give `x + y ≥ 10`.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem log_factorial_le (k : ℕ) :
    Real.logb 2 k.factorial ≤ (k : ℝ) * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Real.logb 2 ((k + 1 : ℕ) : ℝ) ≤ k := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := k))
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.logb_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos k).ne')]
    push_cast at h ⊢
    linarith only [h, ih]

private theorem chiefCubic_lower_of_ten_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hl : 10 ≤ a + b + c) :
    9 * (a + b + c) ^ 2 / 40 + 2 * (a + b + c) ^ 3 / 675 + 2 ≤ chiefCubic a b c := by
  let L := a + b + c
  have ht (w : ℝ) (hw : 0 ≤ w) :
      0 ≤ (w - L / 3) ^ 2 * (w + 2 * L / 3 - 6) :=
    mul_nonneg (sq_nonneg _) (by unfold L; linarith only [hl, hw])
  have h : 9 * L ^ 2 / 40 + 2 * L ^ 3 / 675 + 2 ≤ L ^ 3 / 162 + 2 * L ^ 2 / 9 := by
    obtain ⟨r, hr, he⟩ := exists_nonneg_add_of_le (show 10 ≤ L from hl)
    rw [← he, ← sub_nonneg]
    ring_nf
    positivity
  unfold chiefCubic
  change 9 * L ^ 2 / 40 + 2 * L ^ 3 / 675 + 2 ≤ _
  refine h.trans ?_
  have h₁ := ht a ha
  have h₂ := ht b hb
  have h₃ := ht c hc
  unfold L at *
  linarith only [h₁, h₂, h₃, pow_nonneg ha 3, pow_nonneg hb 3]

private theorem outer_exponent_le {x y k : ℝ} (hx : 5 * k ≤ x) (hy : 0 ≤ y) (hk : 1 ≤ k) :
    (x + k * (k - 1) / 2) * y ≤ 9 * (x + y) ^ 2 / 40 + 2 * (x + y) ^ 3 / 675 := by
  have he : x + k * (k - 1) / 2 ≤ 9 * x / 10 + x ^ 2 / 50 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 5 * k - 5 by linarith)]
  refine (mul_le_mul_of_nonneg_right he hy).trans ?_
  linarith only [sq_nonneg (x - y),
    mul_nonneg (sq_nonneg (x - 2 * y)) (show 0 ≤ 4 * x + y by linarith)]

private theorem outer_exponent_le_cubic {x y a b c : ℝ} {k : ℕ}
    (hx : 5 * (k : ℝ) ≤ x) (hy : 0 ≤ y) (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hl : a + b + c = x + y) :
    (x + (k : ℝ) * (k - 1) / 2) * y + 2 ≤ chiefCubic a b c := by
  rcases hk.eq_or_lt with rfl | hk'
  · have h := chiefCubic_lower ha hb hc
    rw [hl] at h
    norm_num at hx ⊢
    linarith only [h, sq_nonneg (2 * y - x - 3 / 2),
      mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 2 by linarith)]
  · have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk'
    have h := chiefCubic_lower_of_ten_le ha hb hc (by linarith only [hx, hy, hk₂, hl])
    rw [hl] at h
    exact (add_le_add_left (outer_exponent_le hx hy (by linarith)) 2).trans h

private theorem outer_power_le {k t u n : ℕ} (hk : 1 ≤ k) (ht : 32 ^ k ≤ t) (hu : 0 < u)
    (htu : t * u = n) (hn : 0 < n) :
    (((t * k.factorial) ^ u.primeFactorsList.length : ℕ) : ℝ) ≤
      (2 : ℝ) ^ chiefCubic (n.factorization 2) (oddOrderThreeMass n)
        (oddOrderOtherMass (oddPart n)) / 4 := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  let x := Real.logb 2 t
  let y := Real.logb 2 u
  have hx : 5 * (k : ℝ) ≤ x := by
    unfold x
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
    exact_mod_cast ht
  have hy : (u.primeFactorsList.length : ℝ) ≤ y := by
    unfold y
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast two_pow_primeFactorsList_length_le hu.ne'
  have hl : x + y = Real.logb 2 n := by
    unfold x y
    rw [← Real.logb_mul (by positivity) (by positivity), ← Nat.cast_mul, htu]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hb : 0 ≤ x + (k : ℝ) * (k - 1) / 2 :=
    add_nonneg (by linarith only [hx, hk']) (by have := sub_nonneg.mpr hk'; positivity)
  have hfac := Nat.factorial_pos k
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
    ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    Real.logb_mul (by positivity) (by norm_num), Nat.cast_pow, Nat.cast_mul, Real.logb_pow,
    Real.logb_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos k).ne'),
    show Real.logb 2 4 = 2 by
      rw [Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num)]
      norm_num]
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_right (log_factorial_le k) x)
    (Nat.cast_nonneg (α := ℝ) u.primeFactorsList.length)
  have he := outer_exponent_le_cubic hx ((Nat.cast_nonneg _).trans hy) hk
    (Nat.cast_nonneg (α := ℝ) (n.factorization 2)) (oddOrderThreeMass_nonneg n)
    (oddOrderOtherMass_nonneg (odd_oddPart hn.ne').pos.ne') ((log_two_three_other hn).trans hl.symm)
  change (u.primeFactorsList.length : ℝ) * (x + Real.logb 2 k.factorial) + 2 ≤ _
  linarith only [hmul, mul_le_mul_of_nonneg_right hy hb, he]

/-- For each fixed product, the possible outer subgroups use at most a
quarter of the exponential part of the bound at the ambient order. -/
theorem gWith_product_socle_le_cubic {k n : ℕ} (F : Fin k → Type)
    [∀ i, Group (F i)] [∀ i, Finite (F i)] [∀ i, IsSimpleGroup (F i)]
    (hNonabelian : ∀ i, ¬ IsMulCommutative (F i))
    (hOuter : ∀ i, Nat.card (OuterAutomorphismGroup (F i)) ≤ Nat.card (F i))
    (hSize : ∀ i, 32 ≤ Nat.card (F i)) (hk : 1 ≤ k)
    (hd : Nat.card (∀ i, F i) ∣ n) (hn : 0 < n) :
    (gWith (HasRadicalFreeSocleType (∀ i, F i)) n : ℝ) ≤
      (2 : ℝ) ^ chiefCubic (n.factorization 2) (oddOrderThreeMass n)
        (oddOrderOtherMass (oddPart n)) / 4 := by
  let S := ∀ i, F i
  let X := OuterAutomorphismGroup S
  let t := Nat.card S
  let u := n / t
  have ht : 32 ^ k ≤ t := by
    unfold t S
    rw [Nat.card_pi]
    simpa using prod_le_prod (s := univ) fun i _ => hSize i
  have htu : t * u = n := Nat.mul_div_cancel' hd
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at htu; omega
  have hX : Nat.card X ≤ t * k.factorial := by
    have h := card_outer_pi_dvd_prod_mul_factorial F hNonabelian
    rw [Nat.card_fin] at h
    have hp : 0 < ∏ i, Nat.card (OuterAutomorphismGroup (F i)) :=
      prod_pos fun _ _ => Nat.card_pos
    refine (Nat.le_of_dvd (Nat.mul_pos hp (Nat.factorial_pos _)) h).trans ?_
    unfold t S
    rw [Nat.card_pi]
    exact Nat.mul_le_mul_right _ (prod_le_prod fun i _ => hOuter i)
  refine le_trans ?_ (outer_power_le hk ht hu htu hn)
  apply Nat.cast_le.mpr
  refine (gWith_radical_free_of_socle_le_outer_subgroups S n).trans ?_
  have h := card_subgroups_of_order_le_sylow_bounds_shortened X u (Nat.card X)
    (fun _ _ Q => Q.1.card_le_card_group)
  have hz : u.primeFactors.card ≤ u.primeFactorsList.length := List.toFinset_card_le _
  rw [← pow_add, Nat.add_sub_of_le hz] at h
  exact h.trans (Nat.pow_le_pow_left hX _)

end Erdos1160

/-- info: 'Erdos1160.gWith_product_socle_le_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_product_socle_le_cubic
