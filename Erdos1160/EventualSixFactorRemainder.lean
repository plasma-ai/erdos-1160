module

public import Erdos1160.EventualSixFactorHighRoot
public import Erdos1160.EventualOddPrimeThreshold
public import Erdos1160.RelativeOddActualHeight
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Ring

/-! # The eventual large odd-part remainder after all bounded, light and high counts -/

@[expose] public section

open Filter Finset

namespace Erdos1160

def eventualSixFactorRemainderClass (P : ℕ → FiniteGrp.{0} → Prop) (a : ℕ → ℕ) (Q m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  (P n G ∧ ¬ (oddPart n ≤ max Q (2 ^ 165) ∧ relativeOddHeight (oddPart n) ≤ m - (n.factorization 2 + 1)) ∧
    ¬ BoundedOddPartPrimeTimesPrimePower (max (max Q (2 ^ 165)) 33) n ∧
    ¬ (7 * n.factorization 2 ≤ 5 * m ∧ HasSolvableRadicalQuotientIn (HasEventualLightTerminal a m) G)) ∧
    ¬ ((165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2) ∧ eventualHighSixFactorClass a m n G)

def EventualSixFactorRemainderAtWith (s : Finset ℕ) (P : ℕ → FiniteGrp.{0} → Prop) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ s, gWith (eventualSixFactorRemainderClass P a Q m n) n) ≤ K * g (2 ^ m)

/-- The counted families have vanishing relative mass on every subset of the large odd-part rows. -/
theorem eventually_mul_sum_of_six_factor_remainder {M C : ℕ} (hpower : PowerUpperBound M C)
    (S : ℕ → Finset ℕ) (hS : ∀ m n, n ∈ S m → n ∈ Ico 1 (2 ^ m) ∧ 17 ≤ oddPart n)
    (P : ℕ → FiniteGrp.{0} → Prop) (a : ℕ → ℕ → ℕ) (Q K : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, EventualSixFactorRemainderAtWith (S m) P (a m) Q K m) :
    ∀ᶠ m : ℕ in atTop, 8 * (∑ n ∈ S m, gWith (P n) n) ≤ g (2 ^ m) := by
  classical
  let Q' := max Q (2 ^ 165)
  let k := 8 * (K + 1)
  let c := 4 * k
  have hA := eventually_mul_sum_relative_odd_height_le hpower Q' c
  have hB := eventually_mul_sum_bounded_odd_prime_times_prime_power_le hpower (max Q' 33) c
  have hL := eventually_mul_sum_light_six_factor_le a c
  have hH := eventually_mul_sum_high_six_factor_root_le hpower a c
  filter_upwards [hA, hB, hL, hH, hother] with m hA hB hL hH ho
  let A (n : ℕ) := oddPart n ≤ Q' ∧ relativeOddHeight (oddPart n) ≤ m - (n.factorization 2 + 1)
  let B := BoundedOddPartPrimeTimesPrimePower (max Q' 33)
  let L := HasSolvableRadicalQuotientIn (HasEventualLightTerminal (a m) m)
  let H := eventualHighSixFactorClass (a m) m
  let R := eventualSixFactorRemainderClass P (a m) Q m
  let light (n : ℕ) := 7 * n.factorization 2 ≤ 5 * m
  let high (n : ℕ) := 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  let s := S m
  have hs : s ⊆ Ico 1 (2 ^ m) := fun n hn => (hS m n hn).1
  let fA (n : ℕ) := if A n then g n else 0
  let fB (n : ℕ) := if B n then g n else 0
  let fL (n : ℕ) := if light n then gWith L n else 0
  let fH (n : ℕ) := if high n then gWith (H n) n else 0
  have hrow (n : ℕ) : gWith (P n) n ≤
      gWith (R n) n + (fA n + fB n + fL n + fH n) := by
    have hall : gWith (P n) n ≤ g n :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
    by_cases ha : A n
    · simp only [fA, ite_eq_left ha]
      omega
    by_cases hb : B n
    · simp only [fB, ite_eq_left hb]
      omega
    have split (hL' : light n → ¬ high n) (hH' : high n → ¬ light n) :
        gWith (P n) n ≤ gWith (R n) n + fL n + fH n := by
      by_cases hl : light n
      · have hh := hL' hl
        let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L]
        have he := Higman.gWith_le_sum_of_order_cover X (n := n) (P := P n) (by
          intro G _ hG
          by_cases h : L G
          · exact ⟨1, h⟩
          · exact ⟨0, ⟨hG, ha, hb, fun h' => h h'.2⟩, fun h' => hh h'.1⟩)
        simpa [X, Fin.sum_univ_two, fL, fH, hl, hh] using he
      by_cases hh : high n
      · let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, H n]
        have he := Higman.gWith_le_sum_of_order_cover X (n := n) (P := P n) (by
          intro G _ hG
          by_cases h : H n G
          · exact ⟨1, h⟩
          · exact ⟨0, ⟨hG, ha, hb, fun h' => hH' hh h'.1⟩, fun h' => h h'.2⟩)
        simpa [X, Fin.sum_univ_two, fL, fH, hl, hh] using he
      · have he := Higman.gWith_le_of_order_cover (n := n) (P := P n) (Q := R n)
          (fun _ _ hG => ⟨⟨hG, ha, hb, fun h' => hl h'.1⟩, fun h' => hh h'.1⟩)
        simpa [fL, fH, hl, hh] using he
    have he := split (fun hl hh => (Nat.not_lt_of_ge hl) hh.2) (fun hh hl => (Nat.not_lt_of_ge hl) hh.2)
    omega
  have hsum : (∑ n ∈ s, gWith (P n) n) ≤
      (∑ n ∈ s, gWith (R n) n) + ((∑ n ∈ s, fA n) + (∑ n ∈ s, fB n) + (∑ n ∈ s, fL n) + ∑ n ∈ s, fH n) := by
    simp only [← sum_add_distrib]
    exact sum_le_sum fun n _ => hrow n
  have hord (P V : ℕ → Prop) [DecidablePred P] [DecidablePred V] (f : ℕ → ℕ)
      (hsub : s.filter P ⊆ (Ico 1 (2 ^ m)).filter V)
      (hs : c * (∑ n ∈ Ico 1 (2 ^ m) with V n, f n) ≤ g (2 ^ m)) :
      c * (∑ n ∈ s, if P n then f n else 0) ≤ g (2 ^ m) := by
    have h := sum_le_sum_of_subset hsub (f := f)
    rw [sum_filter] at h
    exact (Nat.mul_le_mul_left _ h).trans hs
  have h₁ : c * (∑ n ∈ s, fA n) ≤ g (2 ^ m) := hord A A g (filter_subset_filter _ hs) hA
  have h₂ : c * (∑ n ∈ s, fB n) ≤ g (2 ^ m) := hord B B g (filter_subset_filter _ hs) hB
  have h₃ : c * (∑ n ∈ s, fL n) ≤ g (2 ^ m) := by
    apply hord light _ (gWith L) _ hL
    intro n hn
    obtain ⟨hs, hl⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(hS m n hs).1, (hS m n hs).2, hl⟩
  have h₄ : c * (∑ n ∈ s, fH n) ≤ g (2 ^ m) :=
    hord high high (fun n => gWith (H n) n) (filter_subset_filter _ hs) hH
  let z := (∑ n ∈ s, fA n) + (∑ n ∈ s, fB n) + (∑ n ∈ s, fL n) + ∑ n ∈ s, fH n
  have hz : c * z ≤ 4 * g (2 ^ m) := by
    dsimp only [z]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  have hz' : k * z ≤ g (2 ^ m) := by
    change (4 * k) * z ≤ 4 * g (2 ^ m) at hz
    rw [Nat.mul_assoc] at hz
    omega
  change k * (∑ n ∈ s, gWith (R n) n) ≤ K * g (2 ^ m) at ho
  change 8 * (∑ n ∈ s, gWith (P n) n) ≤ g (2 ^ m)
  apply Nat.le_of_mul_le_mul_left (c := K + 1) _ (Nat.succ_pos K)
  calc
    _ = k * (∑ n ∈ s, gWith (P n) n) := by dsimp [k]; ring
    _ ≤ k * ((∑ n ∈ s, gWith (R n) n) + z) := Nat.mul_le_mul_left _ hsum
    _ = k * (∑ n ∈ s, gWith (R n) n) + k * z := Nat.mul_add _ _ _
    _ ≤ K * g (2 ^ m) + g (2 ^ m) := Nat.add_le_add ho hz'
    _ = _ := by ring


open Classical in
def EventualSixFactorRemainderAt (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  EventualSixFactorRemainderAtWith ((Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ x, PrimeCofactorChain x n))
    largeOddPartOriginalRemainderClass a Q K m

/-- A direct reduction of the original large odd-part remainder, with an arbitrary effective power cutoff. -/
theorem exists_largeOddPartRemainderBound_of_eventual_six_factor {M C : ℕ} (hpower : PowerUpperBound M C)
    (a : ℕ → ℕ → ℕ) (Q K : ℕ) (hother : ∀ᶠ m : ℕ in atTop, EventualSixFactorRemainderAt (a m) Q K m) :
    ∃ T, LargeOddPartRemainderBound T := by
  classical
  apply eventually_atTop.1
  exact eventually_mul_sum_of_six_factor_remainder hpower _ (fun _ _ hn => ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩)
    largeOddPartOriginalRemainderClass a Q K hother

def EventualNonsolvableSixFactorAt (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  EventualSixFactorRemainderAtWith (eventualRemainderAfterSolvableOrders m) eventualRemainderAfterSolvableClasses a Q K m

/-- The alternative reduction counts only the surviving classes on the after-solvable order set. -/
theorem exists_largeOddPartBound_of_eventual_nonsolvable_six_factor {M C : ℕ} (hpower : PowerUpperBound M C)
    (hM : M ≤ 2 ^ 165) (a : ℕ → ℕ → ℕ) (Q K : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, EventualNonsolvableSixFactorAt (a m) Q K m) : ∃ T, LargeOddPartBound T := by
  classical
  have h := eventually_mul_sum_of_six_factor_remainder hpower eventualRemainderAfterSolvableOrders
    (fun _ _ hn => ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩) eventualRemainderAfterSolvableClasses a Q K hother
  apply eventually_atTop.1
  filter_upwards [h, eventually_ge_atTop (2 ^ 31), eventually_ge_atTop (3 * M), eventually_ge_atTop (128 * C)] with m hm h31 h3 hC
  apply large_odd_part_bound_at_of_remainder_after_solvable hpower h31 h3 hM (hC.trans (Nat.lt_two_pow_self (n := m)).le)
  unfold LargeOddPartRemainderAfterSolvableAt LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt LargeOddPartRemainderAfterPrimeCubesWithAt
  calc
    _ = 8 * (∑ n ∈ eventualRemainderAfterSolvableOrders m, gWith (eventualRemainderAfterSolvableClasses n) n) := by
      congr 1
      apply sum_congr
      · ext n
        simp only [eventualRemainderAfterSolvableOrders, mem_filter]
      · intro n _
        rfl
    _ ≤ _ := hm

end Erdos1160
