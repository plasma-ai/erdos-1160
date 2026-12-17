module

public import Erdos1160.NormalPrime
public import Erdos1160.Reduction

/-!
# The tail contribution from a normal prime-order Sylow subgroup

The effective upper bound for powers of two controls the weighted
complement sum. It can be used at the last two exponents to compare the
whole normal-Sylow contribution directly to the Higman lower bound.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The weighted normal prime-order contribution fits the given fraction
of the count at `2 ^ m` under the effective upper bound for powers of two. -/
theorem mul_sum_normal_prime_classes_le (p m L : ℕ) [Fact p.Prime] (hpodd : p ≠ 2)
    {M C : ℕ} (hpower : PowerUpperBound M C) (hm : 8 ≤ m) (hM : M ≤ m - 1)
    (hbudget : 2 * L * C * C ≤ 2 ^ (m - 1)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, gWith (HasNormalPrime p) n) ≤
      g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hM hbudget
  have hp : Nat.Prime p := Fact.out
  have hlog := Nat.log_pos (by decide : 1 < 2) hp.two_le
  have hgeom (n : ℕ) : ∑ r ∈ range n, (2 : ℕ) ^ r < 2 ^ n := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [sum_range_succ, pow_succ]
      omega
  have hweight : (∑ r ∈ range (k + 1), 2 ^ r * g (2 ^ r)) ≤ 2 ^ (k + 1) * g (2 ^ k) := by
    calc
      _ ≤ ∑ r ∈ range (k + 1), 2 ^ r * g (2 ^ k) := by
        apply sum_le_sum
        intro r hr
        exact Nat.mul_le_mul_left _ (g_pow_mono (Nat.le_of_lt_succ (mem_range.mp hr)))
      _ = (∑ r ∈ range (k + 1), 2 ^ r) * g (2 ^ k) := by rw [sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (hgeom (k + 1)).le
  have htotal :
      (∑ n ∈ Ico 1 (2 ^ (k + 2)) with oddPart n = p, gWith (HasNormalPrime p) n) ≤
        2 ^ (k + 1) * g (2 ^ k) := by
    refine (sum_normal_prime_classes_le p (k + 2) hpodd).trans ?_
    exact (sum_le_sum_of_subset (range_subset_range.mpr (by omega))).trans hweight
  have hfirst := two_pow_mul_g_le hpower (k := k) (by omega) (by omega)
  have hsecond := two_pow_mul_g_le hpower (k := k + 1) (by omega) (by omega)
  have hdouble : 2 ^ (k + 1) * g (2 ^ k) = 2 * (2 ^ k * g (2 ^ k)) := by
    rw [pow_succ]
    ring
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (k + 1)) ?_ (by positivity)
  calc
    _ ≤ L * (2 ^ (k + 1) * g (2 ^ k)) * 2 ^ (k + 1) := by gcongr
    _ = 2 * L * (2 ^ k * g (2 ^ k)) * 2 ^ (k + 1) := by rw [hdouble]; ring
    _ ≤ 2 * L * (C * g (2 ^ (k + 1))) * 2 ^ (k + 1) := by gcongr
    _ = 2 * L * C * (2 ^ (k + 1) * g (2 ^ (k + 1))) := by ring
    _ ≤ 2 * L * C * (C * g (2 ^ (k + 2))) := by gcongr
    _ = (2 * L * C * C) * g (2 ^ (k + 2)) := by ring
    _ ≤ 2 ^ (k + 1) * g (2 ^ (k + 2)) := by gcongr
    _ = _ := mul_comm _ _

/-- info: 'Erdos1160.mul_sum_normal_prime_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_sum_normal_prime_classes_le

/-- The normal Sylow three classes fit half the odd-part-three budget. The other
half suffices for all groups with odd part three and a nonnormal Sylow three subgroup. -/
theorem oddPartThreeBound_of_nonnormal_three {T M C : ℕ} (hpower : PowerUpperBound M C)
    (hremaining : ∀ m, T ≤ m →
      16 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        gWith (fun G => ¬ HasNormalPrime 3 G) n) ≤ g (2 ^ m)) :
    OddPartThreeBound (max T (max 8 (max (M + 1) (32 * C * C + 1)))) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro m hm
  simp only [max_le_iff] at hm
  have hbudget : 2 * 16 * C * C ≤ 2 ^ (m - 1) := by
    change 32 * C * C ≤ _
    have hpow := Nat.lt_two_pow_self (n := m - 1)
    omega
  have hnormal := mul_sum_normal_prime_classes_le 3 m 16 (by decide) hpower hm.2.1
    (by omega) hbudget
  have hsplit (n : ℕ) :
      g n = gWith (HasNormalPrime 3) n + gWith (fun G => ¬ HasNormalPrime 3 G) n :=
    g_eq_gWith_add_gWith _ (fun _ _ ⟨e⟩ ⟨N, hN, hcard⟩ =>
      ⟨N.map e.toMonoidHom, hN.map e.toMonoidHom e.surjective,
        (Nat.card_congr (e.subgroupMap N).symm.toEquiv).trans hcard⟩) n
  rw [show ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n =
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        (gWith (HasNormalPrime 3) n + gWith (fun G => ¬ HasNormalPrime 3 G) n) from
    sum_congr rfl (fun n _ => hsplit n), sum_add_distrib]
  have hnon := hremaining m hm.1
  omega

/-- info: 'Erdos1160.oddPartThreeBound_of_nonnormal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oddPartThreeBound_of_nonnormal_three

end Erdos1160
