module

public import Erdos1160.MixedOddThreeFixedSquareTail
public import Erdos1160.MixedOddThreePrefix
public import Erdos1160.MixedOddThreeTailRemainder
public import Erdos1160.NormalPrime
public import Erdos1160.PowerMonotone
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The eventual mixed odd-part-three count
-/

@[expose] public section

open Finset Filter

namespace Erdos1160

private theorem weighted_high_mixed_sum_le (F : ℕ → ℕ) (L m : ℕ) (hL : 9 ≤ L)
    (hF : ∀ a, L + 1 ≤ a → 2 ^ (a - 2) * F a ≤ g (2 ^ (a + 2))) :
    128 * (∑ a ∈ range (m - 1) with L + 1 ≤ a, F a) ≤ g (2 ^ m) := by
  let k := m - 1
  let S := (range k).filter (fun a => L + 1 ≤ a)
  by_cases hk : L + 1 ≤ k
  · have hgeom (j : ℕ) : (∑ i ∈ range j, (2 : ℕ) ^ i) < 2 ^ j := by
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, pow_succ]; omega
    have hsub : S.image (fun a => k - a) ⊆ range (k - L) := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨hb, hbL⟩ := mem_filter.mp hb
      have hbk := mem_range.mp hb
      exact mem_range.mpr (by omega)
    have hgeo :
        (∑ a ∈ S, (2 : ℕ) ^ (k - a)) ≤ 2 ^ (k - L) := by
      have hinj : Set.InjOn (fun a : ℕ => k - a) (S : Set ℕ) := by
        intro a ha b hb he
        have hka := mem_range.mp (mem_filter.mp ha).1
        have hkb := mem_range.mp (mem_filter.mp hb).1
        change k - a = k - b at he
        omega
      calc
        _ = ∑ a ∈ S.image (fun a => k - a), (2 : ℕ) ^ a :=
          (sum_image (g := fun a => k - a) (f := fun a => (2 : ℕ) ^ a) hinj).symm
        _ ≤ _ := (sum_le_sum_of_subset hsub).trans (hgeom _).le
    have hterm (a : ℕ) (ha : a ∈ S) :
        2 ^ (k - 2) * F a ≤ 2 ^ (k - a) * g (2 ^ m) := by
      obtain ⟨ha, haL⟩ := mem_filter.mp ha
      have hak := mem_range.mp ha
      have ham : a + 2 ≤ m := by dsimp only [k] at hak; omega
      calc
        _ = 2 ^ (k - a) * (2 ^ (a - 2) * F a) := by
          rw [← mul_assoc, ← pow_add, show k - a + (a - 2) = k - 2 by omega]
        _ ≤ _ := Nat.mul_le_mul_left _ ((hF a haL).trans (g_pow_mono ham))
    have hsum : 2 ^ (k - 2) * (∑ a ∈ S, F a) ≤ 2 ^ (k - L) * g (2 ^ m) := by
      calc
        _ = ∑ a ∈ S, 2 ^ (k - 2) * F a := Finset.mul_sum _ _ _
        _ ≤ ∑ a ∈ S, 2 ^ (k - a) * g (2 ^ m) := sum_le_sum hterm
        _ = (∑ a ∈ S, 2 ^ (k - a)) * g (2 ^ m) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hgeo
    have hfactor : (2 : ℕ) ^ (k - 2) = 2 ^ (k - L) * 2 ^ (L - 2) := by
      rw [← pow_add, show k - L + (L - 2) = k - 2 by omega]
    rw [hfactor, mul_assoc] at hsum
    have hs := Nat.le_of_mul_le_mul_left hsum (Nat.two_pow_pos _)
    have h128 : (128 : ℕ) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ L - 2)
    exact (Nat.mul_le_mul_right _ h128).trans hs
  · have hs : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha, haL⟩ := mem_filter.mp ha
      have hak := mem_range.mp ha
      omega
    change 128 * (∑ a ∈ S, F a) ≤ _
    rw [hs, sum_empty, mul_zero]
    exact Nat.zero_le _

/-- The mixed odd-part-three count before the core cutoff. -/
noncomputable def mixedFixedSquarePrefixCount (L : ℕ) : ℕ :=
  ∑ a ∈ range (L + 1),
    gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)

private theorem le_g_fixed_square_dyadic (b : ℕ) : b ≤ g (2 ^ (b + 2)) := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    have h := g_pow_strictMono (r := b + 2) (s := b + 1 + 2) (by omega) (by omega)
    exact Nat.succ_le_of_lt (ih.trans_lt h)

/-- The dyadic exponent at which the finite prefix is absorbed. -/
noncomputable def mixedFixedSquareEventualCutoff (M C : ℕ) : ℕ :=
  128 * mixedFixedSquarePrefixCount (mixedFixedSquareTailCutoff M C) + 2

/-- The weighted core counts and the finite prefix bound the mixed
odd-part-three contribution at a given dyadic exponent. -/
theorem mixed_odd_three_bound_of_core_counts {L m : ℕ} (hL : 9 ≤ L)
    (hweights : ∀ n, L ≤ n → 2 ^ (n - 1) * gWith
      (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (2 ^ n * 6) ≤ g (2 ^ (n + 3)))
    (hpre : 128 * mixedFixedSquarePrefixCount L ≤ g (2 ^ m)) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  let P (G : FiniteGrp.{0}) := ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G
  let F (a : ℕ) := gWith P (3 * 2 ^ a)
  have hF (a : ℕ) (ha : L + 1 ≤ a) : 2 ^ (a - 2) * F a ≤ g (2 ^ (a + 2)) := by
    let n := a - 1
    have hn : L ≤ n := by dsimp only [n]; omega
    have he : 2 ^ n * 6 = 3 * 2 ^ a := by
      conv_rhs => rw [show a = n + 1 by dsimp only [n]; omega]
      rw [pow_succ]
      ring
    have hw := hweights n hn
    rw [he, show n - 1 = a - 2 by dsimp only [n]; omega,
      show n + 3 = a + 2 by dsimp only [n]; omega] at hw
    exact hw
  have hhigh := weighted_high_mixed_sum_le F L m hL hF
  let S := (range (m - 1)).filter (fun a => L + 1 ≤ a)
  let T := (range (m - 1)).filter (fun a => ¬ L + 1 ≤ a)
  have hT : T ⊆ range (L + 1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp ha).2)
  have hlow : (∑ a ∈ T, F a) ≤ mixedFixedSquarePrefixCount L := sum_le_sum_of_subset hT
  have hindex := sum_lt_pow_oddPart_eq_prime_le Nat.prime_three m (gWith P)
  change (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith P n) ≤
    ∑ a ∈ range (m - 1), F a at hindex
  rw [← sum_filter_add_sum_filter_not (range (m - 1)) (fun a => L + 1 ≤ a) F] at hindex
  change (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith P n) ≤
    (∑ a ∈ S, F a) + ∑ a ∈ T, F a at hindex
  change 128 * (∑ a ∈ S, F a) ≤ g (2 ^ m) at hhigh
  change 64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith P n) ≤ g (2 ^ m)
  omega

/-- The effective 2-group estimate and a budget for the finite prefix
bound the whole mixed odd-part-three count at a given dyadic exponent. -/
theorem mixed_odd_three_bound_of_powerUpperBound_of_prefix {M C m : ℕ} (hpower : PowerUpperBound M C)
    (hpre : 128 * mixedFixedSquarePrefixCount (mixedFixedSquareTailCutoff M C) ≤ g (2 ^ m)) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  have hcut : 257 ≤ mixedFixedSquareTailCutoff M C := le_max_left _ _
  exact mixed_odd_three_bound_of_core_counts (by omega) (fun _ hn =>
    weighted_mixed_odd_three_classes_le_of_powerUpperBound hpower hn) hpre

/-- The effective 2-group estimate gives the whole mixed odd-part-three
budget at all dyadic exponents beyond the prefix cutoff. -/
theorem mixed_odd_three_bound_of_powerUpperBound {M C : ℕ} (hpower : PowerUpperBound M C) :
    ∀ m, mixedFixedSquareEventualCutoff M C ≤ m →
      64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) :=
  fun m hm => mixed_odd_three_bound_of_powerUpperBound_of_prefix (m := m) hpower
    ((le_g_fixed_square_dyadic _).trans (g_pow_mono hm))

/-- The mixed odd-part-three contribution satisfies the eventual dyadic
budget under the effective 2-group estimate. -/
theorem eventually_mixed_odd_three_bound_of_powerUpperBound {M C : ℕ} (hpower : PowerUpperBound M C) :
    ∀ᶠ m : ℕ in atTop, 64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) :=
  eventually_atTop.2 ⟨_, mixed_odd_three_bound_of_powerUpperBound hpower⟩

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 273 in
/-- When the effective bound starts by core exponent 257 and its constant
fits under the binary core order there, exponent 262 absorbs the prefix. -/
theorem mixed_odd_three_bound_from_262_of_constant_le {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 257) (hC : C ≤ 2 ^ 257) (hm : 262 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  refine mixed_odd_three_bound_of_powerUpperBound_of_prefix (m := m) hpower ?_
  have hcut : mixedFixedSquareTailCutoff M C = 257 :=
    max_eq_left (max_le hM (Nat.clog_le_of_le_pow hC))
  have hconst : 128 * (256 + 2) * C ≤ 2 ^ 273 := by
    calc
      _ ≤ (2 : ℕ) ^ 16 * 2 ^ 257 := Nat.mul_le_mul (by decide : 128 * (256 + 2) ≤ 2 ^ 16) hC
      _ = _ := (pow_add (2 : ℕ) 16 257).symm
  rw [hcut]
  refine Nat.le_trans (m := g (2 ^ 262)) ?_ (g_pow_mono hm)
  unfold mixedFixedSquarePrefixCount
  exact mixed_odd_three_prefix_le (L := 256) (A := 273) hpower hM (by decide) hconst
    (by norm_num [higmanExponent])

set_option exponentiation.threshold 257 in
/-- The mixed budget holds from exponent 262 at parameters M = 257 and C = 7. -/
theorem mixed_odd_three_bound_from_262 (hpower : PowerUpperBound 257 7) {m : ℕ} (hm : 262 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) :=
  mixed_odd_three_bound_from_262_of_constant_le hpower le_rfl
    ((show 7 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by decide : 3 ≤ 257)))
    hm

/-- A bound on the whole mixed count also bounds its uncovered part. -/
theorem mixedOddPartThreeRemainderBound_of_full_mixed_count {T : ℕ}
    (h : ∀ m, T ≤ m →
      64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m)) :
    MixedOddPartThreeRemainderBound T := by
  intro m hm
  refine (Nat.mul_le_mul_left 64 (sum_le_sum fun n _ => ?_)).trans (h m hm)
  exact Set.ncard_le_ncard (Set.image_mono fun _ hG => ⟨hG.1, hG.2.1⟩) (classesWith_finite _ _)

/-- The existing mixed remainder follows from the whole mixed count at
the enlarged cutoff. -/
theorem mixedOddPartThreeRemainderBound_of_powerUpperBound {M C : ℕ} (hpower : PowerUpperBound M C) :
    MixedOddPartThreeRemainderBound (mixedFixedSquareEventualCutoff M C) :=
  mixedOddPartThreeRemainderBound_of_full_mixed_count (mixed_odd_three_bound_of_powerUpperBound hpower)

end Erdos1160

/-- info: 'Erdos1160.eventually_mixed_odd_three_bound_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mixed_odd_three_bound_of_powerUpperBound

/-- info: 'Erdos1160.mixed_odd_three_bound_from_262' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_bound_from_262

/-- info: 'Erdos1160.mixed_odd_three_bound_from_262_of_constant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_bound_from_262_of_constant_le
