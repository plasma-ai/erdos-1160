module

public import Erdos1160.RelativeBoundedOddTail
import all Erdos1160.BoundedOddPartFiniteSum
public import Erdos1160.RelativeSmallOddTail

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed odd parts at their actual distance from the dyadic cutoff -/

@[expose] public section

open Filter Finset

namespace Erdos1160

def relativeOddHeight (q : ℕ) : ℕ := max 5 (9 * q.primeFactors.card / 2 + 1)

def relativeOddHeightBinaryCutoff (q : ℕ) : ℕ :=
  relativeBoundedOddBinaryCutoff q + 18 * relativeOddHeight q

private theorem relative_odd_height_coefficient_le {a q m : ℕ}
    (hq : Odd q) (hheight : relativeOddHeight q ≤ m - (a + 1))
    (ha : relativeOddHeightBinaryCutoff q ≤ a) (hm : 2 ^ a * q < 2 ^ m) :
    ((∑ u ∈ range (min a q + 1), q.factorial ^ (u + q.primeFactorsList.length) *
      2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
  let s := q.log2
  let e := q.primeFactorsList.length
  let w := q.primeFactors.card
  let F := q * (s + 1) * (q + e)
  let Z := a ^ 2 * w + a * (q + 2 * e) + F
  let t := m - (a + 1)
  have hq0 := hq.pos.ne'
  have hstep : a + s < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.log2_self_le hq0)).trans_lt hm
  have hst : s ≤ t := by omega
  let v := max s (relativeOddHeight q)
  have hv : v ≤ t := max_le hst hheight
  have ht : 5 ≤ t := (le_max_left _ _).trans hheight
  have hmt : a + 1 + t = m := Nat.add_sub_of_le (by omega)
  have hgap := higmanExponent_add_relative_gap_ge a t ht
  rw [hmt] at hgap
  have hfact : q.factorial ≤ 2 ^ (q * (s + 1)) := by
    refine (Nat.factorial_le_pow q).trans ?_
    rw [mul_comm q, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := q)).le _
  have hrow (u : ℕ) (hu : u ∈ range (min a q + 1)) :
      q.factorial ^ (u + e) ≤ 2 ^ F ∧
      a * u + (a - u) ^ 2 * w + 2 * (a - u) * e ≤ a ^ 2 * w + a * (q + 2 * e) := by
    have hmin : u ≤ min a q := Nat.le_of_lt_succ (mem_range.mp hu)
    have huq : u ≤ q := hmin.trans (min_le_right _ _)
    constructor
    · calc
        _ ≤ (2 ^ (q * (s + 1))) ^ (u + e) := Nat.pow_le_pow_left hfact _
        _ ≤ (2 ^ (q * (s + 1))) ^ (q + e) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.add_le_add_right huq e)
        _ = _ := (pow_mul 2 (q * (s + 1)) (q + e)).symm
    · have hsub : a - u ≤ a := Nat.sub_le _ _
      calc
        _ ≤ a * q + a ^ 2 * w + 2 * a * e :=
          Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left a huq)
              (Nat.mul_le_mul_right w (Nat.pow_le_pow_left hsub 2)))
            (Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 hsub))
        _ = _ := by ring
  have hsum : (∑ u ∈ range (min a q + 1), q.factorial ^ (u + e) *
      2 ^ (a * u + (a - u) ^ 2 * w + 2 * (a - u) * e)) ≤ 2 ^ (a + Z) := by
    calc
      _ ≤ ∑ _ ∈ range (min a q + 1), 2 ^ Z := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨hq', hbin⟩ := hrow u hu
        have hmul := Nat.mul_le_mul hq'
          (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbin)
        rw [← pow_add] at hmul
        simpa only [Z, add_comm F] using hmul
      _ = (min a q + 1) * 2 ^ Z := by simp
      _ ≤ 2 ^ a * 2 ^ Z := Nat.mul_le_mul_right _
        ((Nat.add_le_add_right (min_le_left a q) 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
      _ = _ := (pow_add _ _ _).symm
  change 9 * (q + 2 * e + 5 + 2 * s + F) + 18 * relativeOddHeight q ≤ a at ha
  have hvbd : 9 * (q + 2 * e + 5 + 2 * v + F) ≤ a := by dsimp [v]; omega
  have hA : (9 : ℝ) * (q + 2 * e + 5 + 2 * (v : ℝ) + F) ≤ a := by exact_mod_cast hvbd
  have hA3 : (3 : ℝ) ≤ a := by
    nlinarith only [hA, show (0 : ℝ) ≤ q + 2 * e + 2 * (v : ℝ) + F by positivity]
  have hneed : 9 * w / 2 + 1 ≤ v  := (le_max_right 5 _).trans (le_max_right s _)
  have hprimeNat : 9 * w + 1 ≤ 2 * v := by omega
  have hprimeR : (9 : ℝ) * w + 1 ≤ 2 * (v : ℝ) := by exact_mod_cast hprimeNat
  have hstR : (v : ℝ) ≤ t := by exact_mod_cast hv
  have hmtR : (a : ℝ) + 1 + t = m := by exact_mod_cast hmt
  have hlinear : (a : ℝ) * (q + 2 * e + 3) + F + 2 * (v : ℝ) + 2 ≤ (a : ℝ) ^ 2 / 9 := by
    have hmul := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ a by positivity)
    have hrest := mul_nonneg (show (0 : ℝ) ≤ a - 1 by linarith only [hA3])
      (show (0 : ℝ) ≤ F + 2 * (v : ℝ) + 2 by positivity)
    nlinarith only [hmul, hrest]
  have hcost : (a : ℝ) + (Z : ℝ) + 2 * m ≤ 2 / 9 * (a : ℝ) ^ 2 * t := by
    have hmain := mul_le_mul_of_nonneg_right hprimeR (sq_nonneg (a : ℝ))
    have hsq : (9 : ℝ) ≤ (a : ℝ) ^ 2 := by
      nlinarith only [hA3, mul_nonneg (show (0 : ℝ) ≤ a - 3 by linarith only [hA3])
        (show (0 : ℝ) ≤ a + 3 by positivity)]
    have hextra := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hstR)
    dsimp [Z]
    push_cast
    nlinarith only [hlinear, hmtR, hmain, hextra]
  have hexp : ((a + Z : ℕ) : ℝ) ≤ higmanExponent m - higmanExponent (a + 1) - 2 * m := by
    push_cast
    linarith only [hcost, hgap]
  calc
    _ ≤ ((2 ^ (a + Z) : ℕ) : ℝ) := by exact_mod_cast hsum
    _ = (2 : ℝ) ^ ((a + Z : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- For a fixed odd part, each order at sufficient dyadic distance fits the stated coefficient. -/
theorem mul_relative_odd_height_order_count_le {M C L m a q : ℕ}
    (hpower : PowerUpperBound M C) (hcut : M ≤ a + 1)
    (hm : 7 ≤ m) (hbudget : L * C ≤ 2 ^ m) (hq : Odd q)
    (hheight : relativeOddHeight q ≤ m - (a + 1))
    (ha : relativeOddHeightBinaryCutoff q ≤ a) (hn : 2 ^ a * q < 2 ^ m) :
    L * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let K : ℕ := ∑ u ∈ range (min a q + 1), q.factorial ^ (u + q.primeFactorsList.length) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
  have hstruct : (g (2 ^ a * q) : ℝ) ≤ (g (2 ^ a) : ℝ) * K := by
    exact_mod_cast g_two_pow_mul_odd_relative_binary_core_le (a := a) hq
  have hcoef := relative_odd_height_coefficient_le hq hheight ha hn
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hcount : (g (2 ^ a * q) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ)) := by
    refine hstruct.trans ?_
    calc
      _ ≤ (C * (2 : ℝ) ^ (higmanExponent (a + 1) - (a : ℝ))) *
          (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
        mul_le_mul (hpower a hcut) hcoef (by positivity) (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent m - (a : ℝ) - 2 * m) := by
        rw [mul_assoc, ← Real.rpow_add htwo]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a]))
        (by positivity)
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * g (2 ^ a * q) ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hbudgetR (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

open Classical in
private theorem eventually_mul_sum_bounded_odd_height_le
    (P : ℕ → ℕ → Prop) (Q A L : ℕ)
    (hhigh : ∀ᶠ m : ℕ in atTop, ∀ n, 0 < n → n < 2 ^ m → oddPart n ≤ Q →
      P m n → A ≤ n.factorization 2 →
      (2 * L) * 2 ^ m * g n ≤ g (2 ^ m)) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≤ Q ∧ P m n,
      g n) ≤ g (2 ^ m) := by
  let U := range (2 ^ A * Q + 1)
  let B := ∑ n ∈ U, g n
  obtain ⟨M, hM⟩ := eventually_atTop.1 hhigh
  refine eventually_atTop.2 ⟨max M ((2 * L) * B + 1), ?_⟩
  intro m hm
  let S := (Ico 1 (2 ^ m)).filter fun n => oddPart n ≤ Q ∧ P m n
  let H := S.filter fun n => A ≤ n.factorization 2
  let T := S.filter fun n => ¬ A ≤ n.factorization 2
  have hcard : H.card ≤ 2 ^ m := (card_filter_le _ _).trans
    ((card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _))
  have htail : (2 * L) * (∑ n ∈ H, g n) ≤ g (2 ^ m) := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ H, (2 * L) * 2 ^ m * g n := by rw [← mul_sum]; ring
      _ ≤ ∑ _ ∈ H, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hnS, hna⟩ := mem_filter.mp hn
        obtain ⟨hnI, hnQ, hnP⟩ := mem_filter.mp hnS
        obtain ⟨hn1, hnm⟩ := mem_Ico.mp hnI
        exact hM m ((le_max_left _ _).trans hm) n (by omega) hnm hnQ hnP hna
      _ = H.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hsub : T ⊆ U := by
    intro n hn
    obtain ⟨hnS, hna⟩ := mem_filter.mp hn
    obtain ⟨_, hnQ, _⟩ := mem_filter.mp hnS
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      n = 2 ^ n.factorization 2 * oddPart n := (two_pow_mul_oddPart n).symm
      _ ≤ 2 ^ A * Q :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)) hnQ
  have hprefix : (2 * L) * (∑ n ∈ T, g n) ≤ g (2 ^ m) := by
    have hsum : (∑ n ∈ T, g n) ≤ B := sum_le_sum_of_subset hsub
    exact (Nat.mul_le_mul_left _ hsum).trans
      ((le_g_two_pow_succ ((2 * L) * B)).trans
        (g_pow_mono ((le_max_right _ _).trans hm)))
  have hsplit : (∑ n ∈ H, g n) + (∑ n ∈ T, g n) = ∑ n ∈ S, g n :=
    sum_filter_add_sum_filter_not S (fun n => A ≤ n.factorization 2) g
  change L * (∑ n ∈ S, g n) ≤ g (2 ^ m)
  rw [← hsplit, Nat.mul_add]
  rw [Nat.mul_assoc] at htail hprefix
  omega
open Classical in
/-- The bounded orders outside their finite set of terminal dyadic diagonals have vanishing relative count. -/
theorem eventually_mul_sum_relative_odd_height_le {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≤ Q ∧
      relativeOddHeight (oddPart n) ≤ m - (n.factorization 2 + 1),
      g n) ≤ g (2 ^ m) := by
  let A := max M ((range (Q + 1)).sup relativeOddHeightBinaryCutoff)
  refine (eventually_mul_sum_bounded_odd_height_le
    (fun m n => relativeOddHeight (oddPart n) ≤ m - (n.factorization 2 + 1)) Q A L ?_).mono ?_
  · filter_upwards [eventually_ge_atTop (max 7 ((2 * L) * C))] with m hm
    intro n hn hnm hnQ hheight hna
    let a := n.factorization 2
    let q := oddPart n
    have hq := odd_oddPart hn.ne'
    have heq : 2 ^ a * q = n := two_pow_mul_oddPart n
    have hcut : M ≤ a + 1 := (le_max_left _ _).trans (hna.trans (Nat.le_succ _))
    have ha : relativeOddHeightBinaryCutoff q ≤ a :=
      (Finset.le_sup (f := relativeOddHeightBinaryCutoff) (mem_range.mpr (Nat.lt_succ_of_le hnQ))).trans
        ((le_max_right _ _).trans hna)
    have hbudget : (2 * L) * C ≤ 2 ^ m :=
      ((le_max_right _ _).trans hm).trans Nat.lt_two_pow_self.le
    have h := mul_relative_odd_height_order_count_le hpower hcut ((le_max_left _ _).trans hm)
      hbudget hq hheight ha (heq.symm ▸ hnm)
    rwa [heq] at h
  · intro m hm
    convert hm using 2
    congr 1
    ext n
    simp only [mem_filter]

end Erdos1160
