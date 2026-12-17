module

public import Erdos1160.HigmanBound
public import Erdos1160.RadicalChiefCensus
public import Erdos1160.TernaryChiefPointwise
import Erdos1160.External.Burnside.Burnside
import Erdos1160.FourTimesOddPointwise
import all Erdos1160.OddOrderRecurrence

/-!
# Comparing the cubic bound with Higman's lower bound

Write `a` for the exponent of two and `y`, `z` for the binary logarithms of
the three-part and the part coprime to six. At fixed cutoff `2^m`, the cubic
bound is largest at an endpoint of the interval of admissible `a` after
combining the two odd parts. For small `a`, keeping the parts separate gives
a second endpoint estimate. Pure powers of three in the odd part are covered
by the two-variable recurrence.
-/

@[expose] public section

namespace Erdos1160

private noncomputable def lowerExponent (m : ℝ) : ℝ :=
  2 / 27 * m ^ 3 - 4 / 9 * m ^ 2 + 2 / 9 * m - 2

private noncomputable def chiefGap (m a : ℝ) : ℝ :=
  lowerExponent m - (2 * m + chiefCubic a (m - a) 0)

/-- The secant line is below the gap on this interval. -/
private theorem chiefGap_le_of_endpoints {m a l u t : ℝ} (hm : 16 ≤ m) (hl : 0 ≤ l)
    (hlu : l < u) (hla : l ≤ a) (hau : a ≤ u)
    (hl' : t ≤ chiefGap m l) (hu' : t ≤ chiefGap m u) : t ≤ chiefGap m a := by
  have hc : 0 ≤ (a + l + u) / 10 + m / 5 - 2 / 3 := by linarith
  have he : (u - l) * (chiefGap m a - t) =
      (u - a) * (chiefGap m l - t) + (a - l) * (chiefGap m u - t) +
        (a - l) * (u - a) * (u - l) * ((a + l + u) / 10 + m / 5 - 2 / 3) := by
    unfold chiefGap chiefCubic
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlu)
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hau) (sub_nonneg.mpr hl'))
    (mul_nonneg (sub_nonneg.mpr hla) (sub_nonneg.mpr hu')))
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hla) (sub_nonneg.mpr hau))
      (sub_nonneg.mpr hlu.le)) hc)

private theorem chiefGap_large {a m : ℝ} (hm : 27 ≤ m) (ha : 2 ≤ a)
    (ht : 4 * a + 12 ≤ 3 * m) : 0 ≤ chiefGap m a := by
  refine chiefGap_le_of_endpoints (l := 2) (u := 3 * m / 4 - 3) (by linarith)
    (by norm_num) (by linarith) ha (by linarith) ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hm
    unfold chiefGap lowerExponent chiefCubic
    ring_nf
    positivity

private theorem chiefGap_intermediate {a m : ℝ} (hm : 17 ≤ m) (ha : 4 ≤ a)
    (ht : 4 * a + 16 ≤ 3 * m) : 0 ≤ chiefGap m a := by
  refine chiefGap_le_of_endpoints (l := 4) (u := 3 * m / 4 - 4) (by linarith)
    (by norm_num) (by linarith) ha (by linarith) ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hm
    unfold chiefGap lowerExponent chiefCubic
    ring_nf
    positivity

private theorem chiefGap_sixteen {a : ℝ} (ha : 4 ≤ a) (ht : a ≤ 8) :
    lowerExponent 16 - 197 ≤ chiefGap 16 a := by
  refine chiefGap_le_of_endpoints (l := 4) (u := 8) le_rfl
    (by norm_num) (by norm_num) ha ht ?_ ?_ <;> norm_num [chiefGap, lowerExponent, chiefCubic]

private theorem chiefCubic_le_of_sum {a y z m : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : a + y + z ≤ m) (hk : 4 ≤ m - a) :
    chiefCubic a y z ≤ chiefCubic a (m - a) 0 := by
  have he : y ≤ m - a - z := by linarith
  have hk' : 0 ≤ (m - a) / 5 - 2 / 3 := by linarith
  calc
    _ ≤ chiefCubic a (m - a - z) z := by
      unfold chiefCubic
      gcongr
    _ ≤ _ := by
      unfold chiefCubic
      linarith only [mul_nonneg (mul_nonneg (hy.trans he) hz) hk', pow_nonneg hz 3]

/-- If the odd part contains a prime at least five, the contribution `z` lies
between `2` and `m - 3` provided `a + y ≥ 3`. -/
private theorem chiefCubic_small {a y z m : ℝ} (hm : 16 ≤ m) (ha : a = 2 ∨ a = 3)
    (hy : 0 ≤ y) (hz : 2 ≤ z) (hs : a + y + z ≤ m) (hk : 3 ≤ a + y) :
    2 * m + chiefCubic a y z ≤ lowerExponent m := by
  have ha₀ : 0 ≤ a := by rcases ha with h | h <;> linarith
  have ha₃ : a ≤ 3 := by rcases ha with h | h <;> linarith
  have hz₀ : 0 ≤ z := by linarith
  have he : y ≤ m - a - z := by linarith
  refine le_trans (b := 2 * m + chiefCubic a (m - a - z) z) ?_ ?_
  · unfold chiefCubic
    gcongr
  let gap (x : ℝ) := lowerExponent m - (2 * m + chiefCubic a (m - a - x) x)
  have hend : 0 ≤ gap 2 ∧ 0 ≤ gap (m - 3) := by
    obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hm
    rcases ha with rfl | rfl <;> constructor <;>
      dsimp [gap, lowerExponent, chiefCubic] <;> ring_nf <;> positivity
  have hl : 0 < m - 3 - 2 := by linarith
  have hc : 0 ≤ (m - a) / 5 - 2 / 3 - (z + 2 + (m - 3)) / 90 := by linarith
  have hu : 0 ≤ m - 3 - z := by linarith
  have hsec : (m - 3 - 2) * gap z =
      (m - 3 - z) * gap 2 + (z - 2) * gap (m - 3) +
        (z - 2) * (m - 3 - z) * (m - 3 - 2) *
          ((m - a) / 5 - 2 / 3 - (z + 2 + (m - 3)) / 90) := by
    dsimp [gap, chiefCubic]
    ring
  apply sub_nonneg.mp
  change 0 ≤ gap z
  apply nonneg_of_mul_nonneg_right _ hl
  rw [hsec]
  exact add_nonneg (add_nonneg (mul_nonneg hu hend.1) (mul_nonneg (sub_nonneg.mpr hz) hend.2))
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) hu) hl.le) hc)

private theorem other_mass_ge_two {q : ℕ} (hq : Odd q) (h : ordCompl[3] q ≠ 1) :
    2 ≤ oddOrderOtherMass q := by
  have h₀ := Nat.ordCompl_pos 3 hq.pos.ne'
  have h₂ : ¬2 ∣ ordCompl[3] q := fun hd => hq.not_two_dvd_nat (hd.trans (Nat.ordCompl_dvd q 3))
  have h₃ := Nat.not_dvd_ordCompl Nat.prime_three hq.pos.ne'
  have h₄ : 4 ≤ ordCompl[3] q := by omega
  unfold oddOrderOtherMass
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast h₀)]
  norm_num
  exact_mod_cast h₄

private theorem lowerExponent_le_g {m : ℕ} (hm : 16 ≤ m) :
    (2 : ℝ) ^ (if m = 16 then 197 else lowerExponent m) ≤ g (2 ^ m) := by
  split
  · next h =>
      subst m
      have h : 2 ^ 197 ≤ Higman.higmanLowerBoundEval 16 := by decide +kernel
      norm_num only [Real.rpow_ofNat]
      exact_mod_cast h.trans (Higman.higmanLowerBoundEval_le 16)
  · exact higman_lower_bound (by omega)

private theorem pointwise_of_log_cubic (A : FiniteGrp.{0} → Prop)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m)
    (hcount : (gWith A n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 n +
      chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n)))) :
    gWith A n ≤ g (2 ^ m) := by
  by_cases hdiv : ¬8 ∣ n ∧ ¬12 ∣ n
  · have h := g_le_g_two_pow_of_not_eight_or_twelve_dvd hdiv.1 hdiv.2 hnm
    exact (restricted_count_le A n).trans h
  have ha₂ : 2 ≤ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by change 4 ∣ n; omega)
  by_cases ht : m < 27 ∧ n.factorization 2 ≤ 3 ∧ ordCompl[3] (oddPart n) = 1
  · obtain ⟨hlt, hsmall, hpow⟩ := ht
    have he : 2 ^ n.factorization 2 * 3 ^ (oddPart n).factorization 3 = n := by
      have hq := Nat.ordProj_mul_ordCompl_eq_self (oddPart n) 3
      rw [hpow, mul_one] at hq
      exact (congrArg (2 ^ n.factorization 2 * ·) hq).trans (two_pow_mul_oddPart n)
    have hsol : g n = gWith (fun G => Group.IsSolvable G) n := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      unfold g gWith
      congr 2
      ext G
      exact ⟨fun hG => ⟨hG, burnside_solvable (hG.trans he.symm)⟩, And.left⟩
    refine (restricted_count_le A n).trans (hsol.le.trans ?_)
    exact he ▸ solvable_ternary_pointwise hm hlt ha₂ hsmall (he.le.trans hnm)
  have hl : Real.logb 2 n ≤ m := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
    exact_mod_cast hnm
  have hsum := (log_two_three_other hn).trans_le hl
  have hy := oddOrderThreeMass_nonneg n
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have ha' : 4 * (n.factorization 2 : ℝ) + 12 ≤ 3 * m := by exact_mod_cast ha
  have hbound : 2 * (m : ℝ) + chiefCubic (n.factorization 2) (oddOrderThreeMass n)
      (oddOrderOtherMass (oddPart n)) ≤ if m = 16 then 197 else lowerExponent m := by
    by_cases hsmall : m < 27 ∧ n.factorization 2 ≤ 3
    · have hcases : (n.factorization 2 : ℝ) = 2 ∨ (n.factorization 2 : ℝ) = 3 := by
        exact_mod_cast (show n.factorization 2 = 2 ∨ n.factorization 2 = 3 by omega)
      have hz := other_mass_ge_two (odd_oddPart hn.ne') (fun h => ht ⟨hsmall.1, hsmall.2, h⟩)
      have hk : 3 ≤ (n.factorization 2 : ℝ) + oddOrderThreeMass n := by
        by_cases h₈ : 8 ∣ n
        · have h₃ : 3 ≤ n.factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp h₈
          exact le_add_of_le_of_nonneg (by exact_mod_cast h₃) hy
        · have h₃ : 1 ≤ n.factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp (by change 3 ∣ n; omega)
          have hlog : 1 ≤ Real.logb 2 3 :=
            le_trans (by norm_num : (1 : ℝ) ≤ 84 / 53) oddOrderLogThreeLower_lt_logb.le
          have he : 1 ≤ oddOrderThreeMass n := one_le_mul_of_one_le_of_one_le
            (by exact_mod_cast h₃) hlog
          linarith only [he, (show (2 : ℝ) ≤ n.factorization 2 by exact_mod_cast ha₂)]
      refine (chiefCubic_small hm' hcases hy hz hsum hk).trans ?_
      split
      · next h => subst m; norm_num [lowerExponent]
      · exact le_rfl
    have hz := oddOrderOtherMass_nonneg (odd_oddPart hn.ne').pos.ne'
    refine (add_le_add_right (chiefCubic_le_of_sum (Nat.cast_nonneg _) hy hz hsum
      (by linarith only [ha', hm'])) _).trans ?_
    by_cases hlarge : 27 ≤ m
    · rw [ite_eq_right (by omega)]
      exact sub_nonneg.mp (chiefGap_large (by exact_mod_cast hlarge)
        (by exact_mod_cast ha₂) ha')
    have h₄ : (4 : ℝ) ≤ n.factorization 2 := by
      exact_mod_cast (show 4 ≤ n.factorization 2 by omega)
    have hs' : 4 * (n.factorization 2 : ℝ) + 16 ≤ 3 * m := by exact_mod_cast hs (by omega)
    split
    · next h =>
        subst m
        have hgap := chiefGap_sixteen h₄ (by norm_num at hs'; linarith)
        unfold chiefGap at hgap
        norm_num
        linarith only [hgap]
    · exact sub_nonneg.mp (chiefGap_intermediate
        (by exact_mod_cast (show 17 ≤ m by omega)) h₄ hs')
  have hc : (gWith A n : ℝ) ≤ g (2 ^ m) := by
    refine hcount.trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans (lowerExponent_le_g hm)
    exact le_trans (by gcongr) hbound
  exact_mod_cast hc

/-- A pointwise bound for the solvable count in terms of the binary exponent.
The estimate for larger cutoffs permits one additional factor of two. -/
theorem solvable_pointwise_of_binary_exponent {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m) :
    gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m) :=
  pointwise_of_log_cubic _ hn hnm hm ha hs (solvable_count_le_log_cubic hn)

/-- At these cutoffs only the radical quotients of order above 1024
require an additional bound. -/
theorem pointwise_of_radical_quotient_census (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 16 ≤ m)
    (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m)
    (hc : ∀ d, d ∣ n → 1024 < d → 2 < d.primeFactors.card →
      gWith (fun G => solvableRadical G = ⊥ ∧ P G) d ≤ d ^ (1 + Nat.log 2 d / 3)) :
    gWith (HasSolvableRadicalQuotientIn P) n ≤ g (2 ^ m) :=
  pointwise_of_log_cubic _ hn hnm hm ha hs (radical_quotient_count_le_of_census P hP hn hc)

/-- A bound on the number of groups with trivial solvable radical at
each nontrivial divisor above 1024 suffices for the full comparison. -/
theorem pointwise_of_local_radical_free_count {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m)
    (hc : ∀ d, d ∣ n → 1024 < d → 2 < d.primeFactors.card →
      gWith (fun G => solvableRadical G = ⊥) d ≤ d ^ (1 + Nat.log 2 d / 3)) :
    g n ≤ g (2 ^ m) := by
  have h := pointwise_of_radical_quotient_census (fun _ => True)
    (fun _ _ _ => Iff.rfl) hn hnm hm ha hs (by simpa only [and_true] using hc)
  simpa only [gWith, HasSolvableRadicalQuotientIn, and_true, g] using h

/-- The comparison holds unconditionally for the classes whose solvable
radical has index at most 1024. -/
theorem small_radical_quotient_pointwise {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m) :
    gWith (fun G => Nat.card (G ⧸ solvableRadical G) ≤ 1024) n ≤ g (2 ^ m) := by
  apply pointwise_of_radical_quotient_census (fun G => Nat.card G ≤ 1024)
    (fun E F e => by rw [Nat.card_congr e.toEquiv]) hn hnm hm ha hs
  intro d _ hd _
  have he : classesWith (fun G => solvableRadical G = ⊥ ∧ Nat.card G ≤ 1024) d = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hG, _, hc⟩, rfl⟩
    omega
  change (classesWith _ d).ncard ≤ _
  rw [he, Set.ncard_empty]
  exact Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.solvable_pointwise_of_binary_exponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_pointwise_of_binary_exponent

/-- info: 'Erdos1160.small_radical_quotient_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.small_radical_quotient_pointwise

/-- info: 'Erdos1160.pointwise_of_local_radical_free_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_local_radical_free_count
