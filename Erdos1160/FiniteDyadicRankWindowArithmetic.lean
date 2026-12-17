module

public import Erdos1160.FiniteDyadicRankWindow

/-!
# The eight outside-rank subtotals
-/

@[expose] public section

namespace Erdos1160

/-- Binary exponents for the outside-rank subtotals. -/
def finiteDyadicOutsideBits : ℕ → ℕ
  | 47 => 7012
  | 48 => 7633
  | 49 => 8122
  | 50 => 8595
  | 51 => 9188
  | 52 => 9722
  | 53 => 10268
  | 54 => 10935
  | _ => 0

private def priorCap (n d b : ℕ) (row : ℕ → ℕ) : ℕ → ℕ
  | 0 => b
  | j + 1 =>
    let m := 47 + j
    let old := priorCap n d b row j
    if d < m then min old (row m * 2 ^ finiteDyadicDescentExponent d (m - d) (n - m))
    else old

private theorem priorCap_actual (n d j : ℕ) :
    finiteDyadicPriorRankCap n d j = priorCap n d (finiteDyadicRootRankCap n d) dyadicRowIntegerCap j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [finiteDyadicPriorRankCap, priorCap, ih]

private theorem priorCap_mono {n d b b' j : ℕ} {row row' : ℕ → ℕ}
    (hb : b ≤ b') (hr : ∀ m, 47 ≤ m → m < 47 + j → row m ≤ row' m) :
    priorCap n d b row j ≤ priorCap n d b' row' j := by
  induction j with
  | zero => exact hb
  | succ j ih =>
    have hold := ih (fun m hm hlt => hr m hm (by omega))
    simp only [priorCap]
    split
    · exact min_le_min hold (Nat.mul_le_mul_right _ (hr _ (by omega) (by omega)))
    · exact hold

private def lowerRowCap (m : ℕ) := 2 ^ (twoGroupBound m / 4) + 1

private def upperRowCap (m : ℕ) := 3 * 2 ^ (twoGroupBound m / 4 - 1)

set_option exponentiation.threshold 65536 in
private theorem rowCap_bounds {m : ℕ} (hlo : 47 ≤ m) (hhi : m < 55) :
    lowerRowCap m ≤ dyadicRowIntegerCap m ∧ dyadicRowIntegerCap m ≤ upperRowCap m := by
  have hc : ∀ i : Fin 8,
      let t := 47 + i.val
      (lowerRowCap t ^ 2) ^ 2 ≤ 2 ^ twoGroupBound t ∧
        2 ^ twoGroupBound t < (upperRowCap t ^ 2) ^ 2 := by decide +kernel
  have h := hc ⟨m - 47, by omega⟩
  dsimp only at h
  rw [show 47 + (m - 47) = m by omega] at h
  exact ⟨Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr h.1),
    (Nat.sqrt_lt'.mpr (Nat.sqrt_lt'.mpr h.2)).le⟩

private def scalarCap (n d : ℕ) : ℕ :=
  let b := 2 ^ singleStepRankBits n d
  if d < n then min b ((d / 2 + 1) * 2 ^ d * 2 ^ finiteDyadicDescentExponent d 1 (n - (d + 1)))
  else b

private theorem scalarCap_upper (n d : ℕ) : finiteDyadicRootRankCap n d ≤ scalarCap n d := by
  unfold finiteDyadicRootRankCap scalarCap
  by_cases h1 : d < n
  · simp only [ite_eq_left h1]
    split
    · exact min_le_left _ _
    · exact le_rfl
  · simp only [ite_eq_right h1, le_refl]

private def upperSubtotal (n : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), if InFiniteDyadicRankInterval n i.val then 0
    else priorCap n i.val (scalarCap n i.val) upperRowCap (n - 47)

private theorem subtotal_upper {n : ℕ} (hlo : 47 ≤ n) (hhi : n < 55) :
    finiteDyadicRankSubtotal n ≤ upperSubtotal n := by
  unfold finiteDyadicRankSubtotal upperSubtotal
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · rw [priorCap_actual]
    exact priorCap_mono (scalarCap_upper _ _) fun m hm hlt => (rowCap_bounds hm (by omega)).2

private theorem rank_lower {n d : ℕ} (hd : d ≤ n) (hout : ¬ InFiniteDyadicRankInterval n d)
    (hlo : 47 ≤ n) (hhi : n < 55) :
    priorCap n d (finiteDyadicRootRankCap n d) lowerRowCap (n - 47) ≤ finiteDyadicRankSubtotal n := by
  have hc := priorCap_mono (n := n) (d := d) (j := n - 47) (b := finiteDyadicRootRankCap n d)
    (b' := finiteDyadicRootRankCap n d) le_rfl
    (row := lowerRowCap) (row' := dyadicRowIntegerCap) (fun m hm hlt => (rowCap_bounds hm (by omega)).1)
  rw [← priorCap_actual] at hc
  let i : Fin (n + 1) := ⟨d, by omega⟩
  have hs := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun k => if InFiniteDyadicRankInterval n k.val then 0 else finiteDyadicPriorRankCap n k.val (n - 47))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hi : ¬ InFiniteDyadicRankInterval n i.val := hout
  rw [ite_eq_right hi] at hs
  exact hc.trans hs

private def dominantRank : ℕ → ℕ
  | 48 => 10
  | 49 | 50 => 11
  | 51 | 52 | 53 => 12
  | _ => 13

set_option exponentiation.threshold 65536 in
set_option maxHeartbeats 0 in
private theorem finiteDyadicOutsideBits_check :
    ∀ i : Fin 8, let n := 47 + i.val
      2 ^ (finiteDyadicOutsideBits n - 1) < finiteDyadicRankSubtotal n ∧
        finiteDyadicRankSubtotal n ≤ 2 ^ finiteDyadicOutsideBits n ∧
        finiteDyadicOutsideBits n + 8 ≤ twoGroupBound n / 4 := by
  have h47 : 2 ^ (finiteDyadicOutsideBits 47 - 1) < finiteDyadicRankSubtotal 47 ∧
      finiteDyadicRankSubtotal 47 ≤ 2 ^ finiteDyadicOutsideBits 47 ∧
      finiteDyadicOutsideBits 47 + 8 ≤ twoGroupBound 47 / 4 := by decide +kernel
  have hc : ∀ j : Fin 7,
      let n := 48 + j.val
      let d := dominantRank n
      d ≤ n ∧ ¬ InFiniteDyadicRankInterval n d ∧
      2 ^ (finiteDyadicOutsideBits n - 1) < priorCap n d (finiteDyadicRootRankCap n d) lowerRowCap (n - 47) ∧
        upperSubtotal n ≤ 2 ^ finiteDyadicOutsideBits n ∧
        finiteDyadicOutsideBits n + 8 ≤ twoGroupBound n / 4 := by decide +kernel
  intro i
  dsimp only
  by_cases h0 : i.val = 0
  · simpa only [h0, add_zero] using h47
  · have h := hc ⟨i.val - 1, by omega⟩
    dsimp only at h
    rw [show 48 + (i.val - 1) = 47 + i.val by omega] at h
    exact ⟨h.2.2.1.trans_le (rank_lower h.1 h.2.1 (by omega) (by omega)),
      (subtotal_upper (by omega) (by omega)).trans h.2.2.2.1, h.2.2.2.2⟩

/-- The aggregate outside charge has the displayed least binary exponent and
consumes at most one part in 256 of the integer-bit budget in every row. -/
theorem finiteDyadicRankSubtotal_sharp_ceiling {n : ℕ} (hlo : 47 ≤ n) (hhi : n < 55) :
    2 ^ (finiteDyadicOutsideBits n - 1) < finiteDyadicRankSubtotal n ∧
      finiteDyadicRankSubtotal n ≤ 2 ^ finiteDyadicOutsideBits n ∧
      finiteDyadicOutsideBits n + 8 ≤ twoGroupBound n / 4 := by
  have h := finiteDyadicOutsideBits_check ⟨n - 47, by omega⟩
  dsimp only at h
  rwa [show 47 + (n - 47) = n by omega] at h

/-- The exact remaining allowance subtracts the outside-rank subtotal from
the integer fourth root. The verified ceiling ensures that subtraction is exact. -/
theorem twoGroupCountsBelow_55_of_exact_rank_interval_allowances
    (h : ∀ n, 47 ≤ n → n < 55 →
      gWith (fun G => InFiniteDyadicRankInterval n (Group.rank G)) (2 ^ n) ≤
        dyadicRowIntegerCap n - finiteDyadicRankSubtotal n) : TwoGroupCountsBelow 55 := by
  apply twoGroupCountsBelow_55_of_finiteDyadicRankIntervals
  intro n hlo hhi
  obtain ⟨_, hb, hr⟩ := finiteDyadicRankSubtotal_sharp_ceiling hlo hhi
  have hroot : (2 : ℕ) ^ (twoGroupBound n / 4) ≤ dyadicRowIntegerCap n := by
    unfold dyadicRowIntegerCap
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h := Nat.div_mul_le_self (twoGroupBound n) 4
      omega)
  have hpaid := hb.trans ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega :
    finiteDyadicOutsideBits n ≤ twoGroupBound n / 4)).trans hroot)
  exact (Nat.add_le_add_right (h n hlo hhi) _).trans_eq (Nat.sub_add_cancel hpaid)

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_55_of_exact_rank_interval_allowances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_55_of_exact_rank_interval_allowances
