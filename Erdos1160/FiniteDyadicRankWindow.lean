module

public import Erdos1160.DyadicMiddleRankBridge
public import Erdos1160.FourElementFrattiniRankDescendants
import all Erdos1160.TwoGroupExtremeRanks
public import Mathlib.Data.Nat.Sqrt

/-!
# Finite dyadic rows from rank-preserving quotients
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The largest integer whose fourth power fits the quarter-bit row. -/
def dyadicRowIntegerCap (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (2 ^ twoGroupBound n))

private theorem le_dyadicRowIntegerCap_iff (n x : ℕ) :
    x ≤ dyadicRowIntegerCap n ↔ x ^ 4 ≤ 2 ^ twoGroupBound n := by
  unfold dyadicRowIntegerCap
  rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]

/-- Binary choices left after a rank-preserving quotient of positive excess. -/
def finiteDyadicDescentExponent (d k s : ℕ) : ℕ :=
  s * ((d + 1).choose 2 + (k - 1) * d) + d * s.choose 2

/-- The least bound from the elementary quotient and the quotients with Frattini
subgroup of order two or four, where their dimensions permit them. -/
def finiteDyadicRootRankCap (n d : ℕ) : ℕ :=
  let b := 2 ^ singleStepRankBits n d
  if d < n then
    let a := min b ((d / 2 + 1) * 2 ^ d * 2 ^ finiteDyadicDescentExponent d 1 (n - (d + 1)))
    if 0 < d ∧ d + 2 ≤ n then
      min a (fourElementFrattiniRankCap d * 2 ^ finiteDyadicDescentExponent d 2 (n - (d + 2)))
    else a
  else b

private theorem rank_count_le_finiteDyadicRootRankCap (n d : ℕ) (hd : d ≤ n) :
    gWith (fun G => Group.rank G = d) (2 ^ n) ≤ finiteDyadicRootRankCap n d := by
  have h0 := rank_two_group_classes_singleStep_le d (n - d)
  rw [Nat.add_sub_of_le hd] at h0
  change gWith (fun G => Group.rank G = d) (2 ^ n) ≤ 2 ^ singleStepRankBits n d at h0
  unfold finiteDyadicRootRankCap
  by_cases h1 : d < n
  · rw [ite_eq_left h1]
    have hc := (rank_two_group_classes_le_positive_quotient_mul d 0 (n - (d + 1))).trans
      (Nat.mul_le_mul_right _ (almost_full_rank_binary_classes_le d))
    change gWith (fun G => Group.rank G = d) (2 ^ (d + 1 + (n - (d + 1)))) ≤ _ at hc
    rw [Nat.add_sub_of_le h1] at hc
    have h1' : gWith (fun G => Group.rank G = d) (2 ^ n) ≤
        (d / 2 + 1) * 2 ^ d * 2 ^ finiteDyadicDescentExponent d 1 (n - (d + 1)) := by
      simpa [finiteDyadicDescentExponent] using hc
    by_cases h2 : 0 < d ∧ d + 2 ≤ n
    · rw [ite_eq_left h2]
      have h4 := rank_two_group_classes_fourElementRoot_le d (n - (d + 2)) h2.1
      rw [Nat.add_sub_of_le h2.2] at h4
      exact le_min (le_min h0 h1') (by simpa [finiteDyadicDescentExponent] using h4)
    · rw [ite_eq_right h2]
      exact le_min h0 h1'
  · rw [ite_eq_right h1]
    exact h0

/-- The first `j` earlier table rows, starting at 47, supply alternative
rank-preserving quotients. A quotient rank cannot exceed its order exponent. -/
def finiteDyadicPriorRankCap (n d : ℕ) : ℕ → ℕ
  | 0 => finiteDyadicRootRankCap n d
  | j + 1 =>
    let m := 47 + j
    let b := finiteDyadicPriorRankCap n d j
    if d < m then min b (dyadicRowIntegerCap m * 2 ^ finiteDyadicDescentExponent d (m - d) (n - m))
    else b

private theorem rank_count_le_finiteDyadicPriorRankCap {n d : ℕ}
    (hd : d ≤ n) (hprior : ∀ m, 47 ≤ m → m < n → g (2 ^ m) ^ 4 ≤ 2 ^ twoGroupBound m)
    (j : ℕ) (hj : 47 + j ≤ n) :
    gWith (fun G => Group.rank G = d) (2 ^ n) ≤ finiteDyadicPriorRankCap n d j := by
  induction j with
  | zero => exact rank_count_le_finiteDyadicRootRankCap n d hd
  | succ j ih =>
    let m := 47 + j
    have hm : m < n := by dsimp [m]; omega
    unfold finiteDyadicPriorRankCap
    have hold := ih (by omega)
    by_cases hdm : d < m
    · rw [ite_eq_left hdm]
      apply le_min hold
      have hq : gWith (fun G => Group.rank G = d) (2 ^ m) ≤ g (2 ^ m) := by
        apply Set.ncard_le_ncard _ (classes_finite _)
        rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
        exact ⟨G, hG, rfl⟩
      have hcap := (le_dyadicRowIntegerCap_iff m (g (2 ^ m))).2 (hprior m (by dsimp [m]; omega) hm)
      have hc := rank_two_group_classes_le_positive_quotient_mul d (m - d - 1) (n - m)
      rw [show d + (m - d - 1 + 1) = m by omega, Nat.add_sub_of_le hm.le] at hc
      exact hc.trans (Nat.mul_le_mul_right _ (hq.trans hcap))
    · rw [ite_eq_right hdm]
      exact hold

/-- Inclusive residual rank interval in each of the eight finite rows. -/
def finiteDyadicRankInterval : ℕ → ℕ × ℕ
  | 47 => (9, 37)
  | 48 => (11, 38)
  | 49 => (12, 39)
  | 50 => (12, 40)
  | 51 => (13, 41)
  | 52 => (13, 41)
  | 53 => (13, 42)
  | 54 => (14, 43)
  | _ => (0, 0)

def InFiniteDyadicRankInterval (n d : ℕ) : Prop :=
  (finiteDyadicRankInterval n).1 ≤ d ∧ d ≤ (finiteDyadicRankInterval n).2

instance (n d : ℕ) : Decidable (InFiniteDyadicRankInterval n d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sum of the individual verified rank bounds outside the residual interval. -/
def finiteDyadicRankSubtotal (n : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), if InFiniteDyadicRankInterval n i.val then 0
    else finiteDyadicPriorRankCap n i.val (n - 47)

/-- The outside rank charge applies also to restricted families, so it can be
combined with existing group-structure exclusions. -/
theorem gWith_le_finiteDyadicRankInterval_add (P : FiniteGrp.{0} → Prop) {n : ℕ}
    (hlo : 47 ≤ n) (hprior : ∀ m, 47 ≤ m → m < n → g (2 ^ m) ^ 4 ≤ 2 ^ twoGroupBound m) :
    gWith P (2 ^ n) ≤ gWith (fun G => P G ∧ InFiniteDyadicRankInterval n (Group.rank G)) (2 ^ n) +
      finiteDyadicRankSubtotal n := by
  let OUT (G : FiniteGrp.{0}) := ¬ InFiniteDyadicRankInterval n (Group.rank G)
  let Q (i : Fin (n + 1)) (G : FiniteGrp.{0}) := Group.rank G = i.val ∧
    ¬ InFiniteDyadicRankInterval n i.val
  have ho : gWith OUT (2 ^ n) ≤ ∑ i : Fin (n + 1), gWith (Q i) (2 ^ n) :=
    Higman.gWith_le_sum_of_order_cover Q fun G hG h => ⟨⟨Group.rank G,
      Nat.lt_succ_of_le (rank_le_order_exponent n G hG)⟩, rfl, h⟩
  have hout : gWith OUT (2 ^ n) ≤ finiteDyadicRankSubtotal n := by
    apply ho.trans
    apply sum_le_sum
    intro i _
    by_cases hi : InFiniteDyadicRankInterval n i.val
    · simp [hi, gWith, Q]
    · rw [ite_eq_right hi]
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans
        (rank_count_le_finiteDyadicPriorRankCap (Nat.le_of_lt_succ i.isLt) hprior _ (by omega))
  refine le_trans ?_ (Nat.add_le_add_left hout _)
  apply le_trans _ (Set.ncard_union_le _ _)
  apply Set.ncard_le_ncard _ ((classesWith_finite _ _).union (classesWith_finite _ _))
  rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
  by_cases hi : InFiniteDyadicRankInterval n (Group.rank G)
  · exact Or.inl ⟨G, ⟨hG, hp, hi⟩, rfl⟩
  · exact Or.inr ⟨G, ⟨hG, hi⟩, rfl⟩

/-- The eight residual intervals suffice. Each proved earlier row is available
when bounding rank-preserving descendants in the next row. -/
theorem twoGroupCountsBelow_55_of_finiteDyadicRankIntervals
    (h : ∀ n, 47 ≤ n → n < 55 →
      gWith (fun G => InFiniteDyadicRankInterval n (Group.rank G)) (2 ^ n) +
        finiteDyadicRankSubtotal n ≤ dyadicRowIntegerCap n) : TwoGroupCountsBelow 55 := by
  have hrows (n : ℕ) : 47 ≤ n → n < 55 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hlo hhi
      have hp := gWith_le_finiteDyadicRankInterval_add (fun _ => True) hlo
        (fun m hm hmn => ih m hmn hm (hmn.trans hhi))
      have htotal : g (2 ^ n) ≤
          gWith (fun G => InFiniteDyadicRankInterval n (Group.rank G)) (2 ^ n) +
            finiteDyadicRankSubtotal n := by
        simpa only [g, gWith, and_true, true_and] using hp
      exact (le_dyadicRowIntegerCap_iff n _).1 (htotal.trans (h n hlo hhi))
  exact fun n hlo _ hhi => hrows n hlo hhi

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_55_of_finiteDyadicRankIntervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_55_of_finiteDyadicRankIntervals
