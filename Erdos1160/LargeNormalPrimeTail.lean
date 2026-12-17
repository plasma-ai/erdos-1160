module

public import Erdos1160.NormalPrimeTail

/-!
# Large prime odd parts with a normal Sylow subgroup

At each order the contribution is bounded by the weighted complement count.
For a prime odd part at least five the complement exponent lies at
least three below the comparison exponent. Three successive power-of-two
comparisons absorb both the complement weight and the number of orders.
-/

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160

/-- All classes with prime odd part at least five and a normal Sylow subgroup of
that prime order fit the given fraction of the comparison count. -/
theorem mul_sum_normal_prime_ge_five_classes_le (m L : ℕ)
    {M C : ℕ} (hpower : PowerUpperBound M C) (hm : 9 ≤ m) (hM : M ≤ m - 2)
    (hbudget : L * C ^ 3 ≤ 2 ^ (m - 3)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 5 ≤ oddPart n,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤
        g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega] at hM
  rw [Nat.add_sub_cancel] at hbudget
  let orders := (Ico 1 (2 ^ (k + 3))).filter (fun n => 5 ≤ oddPart n)
  let F (n : ℕ) := gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n
  change L * (∑ n ∈ orders, F n) ≤ g (2 ^ (k + 3))
  have hterm (n : ℕ) (hn : n ∈ orders) : F n ≤ 2 ^ k * g (2 ^ k) := by
    let p := oddPart n
    let a := n.factorization 2
    have ⟨hinterval, hbig⟩ := mem_filter.mp hn
    by_cases hp : p.Prime
    · have hne : p ≠ 2 := by omega
      have hcop := (Nat.coprime_two_left.2 (hp.odd_of_ne_two hne)).symm
      have horder : p * 2 ^ a = n := (Nat.mul_comm _ _).trans (two_pow_mul_oddPart n)
      have hpow : 2 ^ (a + 2) < 2 ^ (k + 3) := by
        calc
          _ = 2 ^ a * 4 := by rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
          _ ≤ 2 ^ a * p := Nat.mul_le_mul_left _ (by omega)
          _ = n := (Nat.mul_comm _ _).trans horder
          _ < _ := (mem_Ico.mp hinterval).2
      have ha : a ≤ k := by
        have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
        omega
      let : Fact p.Prime := ⟨hp⟩
      calc
        F n = gWith (HasNormalPrime p) n := by simp [F, ← show p = oddPart n from rfl, hp]
        _ = gWith (HasNormalPrime p) (p * 2 ^ a) := congrArg _ horder.symm
        _ ≤ 2 ^ a * g (2 ^ a) := normal_prime_classes_le p (2 ^ a) (hcop.pow_right a)
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (g_pow_mono ha)
    · simp [F, ← show p = oddPart n from rfl, hp, gWith]
  have hcard : orders.card ≤ 2 ^ (k + 3) :=
    (card_filter_le _ _).trans (by simp)
  have htotal : (∑ n ∈ orders, F n) ≤ 2 ^ (k + 3) * (2 ^ k * g (2 ^ k)) := by
    calc
      _ ≤ ∑ _n ∈ orders, (2 ^ k * g (2 ^ k)) := sum_le_sum hterm
      _ = orders.card * (2 ^ k * g (2 ^ k)) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hfirst := two_pow_mul_g_le hpower (k := k) hM (by omega)
  have hsecond := two_pow_mul_g_le hpower (k := k + 1) (by omega) (by omega)
  have hthird := two_pow_mul_g_le hpower (k := k + 2) (by omega) (by omega)
  have hadvance :
      (2 ^ k * g (2 ^ k)) * (2 ^ (k + 1) * 2 ^ (k + 2)) ≤ C ^ 3 * g (2 ^ (k + 3)) := by
    calc
      _ ≤ C * g (2 ^ (k + 1)) * (2 ^ (k + 1) * 2 ^ (k + 2)) :=
        Nat.mul_le_mul_right _ hfirst
      _ = C * (2 ^ (k + 1) * g (2 ^ (k + 1))) * 2 ^ (k + 2) := by ring
      _ ≤ C * (C * g (2 ^ (k + 2))) * 2 ^ (k + 2) := by gcongr
      _ = C ^ 2 * (2 ^ (k + 2) * g (2 ^ (k + 2))) := by ring
      _ ≤ C ^ 2 * (C * g (2 ^ (k + 3))) := by gcongr
      _ = _ := by ring
  have hscale : L * C ^ 3 * 2 ^ (k + 3) ≤ 2 ^ (k + 1) * 2 ^ (k + 2) := by
    calc
      _ ≤ 2 ^ k * 2 ^ (k + 3) := Nat.mul_le_mul_right _ hbudget
      _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (k + 1) * 2 ^ (k + 2)) ?_ (by positivity)
  calc
    _ ≤ L * (2 ^ (k + 3) * (2 ^ k * g (2 ^ k))) * (2 ^ (k + 1) * 2 ^ (k + 2)) := by
      gcongr
    _ = L * 2 ^ (k + 3) * ((2 ^ k * g (2 ^ k)) * (2 ^ (k + 1) * 2 ^ (k + 2))) := by
      ring
    _ ≤ L * 2 ^ (k + 3) * (C ^ 3 * g (2 ^ (k + 3))) := Nat.mul_le_mul_left _ hadvance
    _ = (L * C ^ 3 * 2 ^ (k + 3)) * g (2 ^ (k + 3)) := by ring
    _ ≤ (2 ^ (k + 1) * 2 ^ (k + 2)) * g (2 ^ (k + 3)) :=
      Nat.mul_le_mul_right _ hscale
    _ = _ := mul_comm _ _

/-- info: 'Erdos1160.mul_sum_normal_prime_ge_five_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_sum_normal_prime_ge_five_classes_le

/-- The bound for the normal prime Sylow family at odd parts at least seventeen. -/
theorem mul_sum_large_normal_prime_classes_le (m L : ℕ)
    {M C : ℕ} (hpower : PowerUpperBound M C) (hm : 9 ≤ m) (hM : M ≤ m - 2)
    (hbudget : L * C ^ 3 ≤ 2 ^ (m - 3)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤
        g (2 ^ m) := by
  refine (Nat.mul_le_mul_left L (sum_le_sum_of_subset ?_)).trans
    (mul_sum_normal_prime_ge_five_classes_le m L hpower hm hM hbudget)
  intro n hn
  obtain ⟨hmem, hlarge⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hmem, by omega⟩

/-- info: 'Erdos1160.mul_sum_large_normal_prime_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_sum_large_normal_prime_classes_le

end Erdos1160
