module

public import Erdos1160.LaterPowerCountedRemainder
public import Erdos1160.InductiveBinaryKernelJoin
import all Erdos1160.InductiveBinaryKernelJoin
public import Erdos1160.LaterRankSylowKernelSum
public import Erdos1160.OddNormalChiefWindow
import Erdos1160.HigmanSimsFiniteCriticalEndpoint
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Strict cumulative induction with binary kernels and normal odd subgroups -/

public section

open Finset

namespace Erdos1160

/-- The five kernel families can be counted from the earlier pointwise
comparisons and a power bound available at half the cutoff exponent. -/
theorem mul_sum_inductiveBinaryKernelFamily_le_of_later_power {M C m L : ℕ}
    (hm : 256 ≤ m) (hL : 256*(5*L) ≤ 2^m) (hp : FinitePointwise m)
    (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : 2*M ≤ m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (InductiveBinaryKernelFamily m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let F := InductiveShortTerminalEdgeClass m
  let K := LargeMinimalBinaryKernelClass m
  let B := HasComplementedBinaryKernelInWindow m
  let Z := HasSmallCenterBinaryKernelInWindow m
  let R := HasLowRankSylowKernelInWindow m
  have hrow (n : ℕ) : gWith (InductiveBinaryKernelFamily m n) n ≤
      gWith (F n) n + (gWith (K n) n + (gWith B n + (gWith Z n + gWith R n))) := by
    let A : Fin 5 → FiniteGrp.{0} → Prop := ![F n,K n,B,Z,R]
    have h := Higman.gWith_le_sum_of_order_cover A (n := n) (P := InductiveBinaryKernelFamily m n) (by
      intro G _ h
      change F n G ∨ K n G ∨ B G ∨ Z G ∨ R G at h
      rcases h with h | h | h | h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩)
    simpa [A,Fin.sum_univ_succ,Nat.add_assoc] using h
  have hz : M ≤ m/2+1 := by omega
  have hmax := hz.trans (le_max_right 56 (m/2+1))
  have hF := mul_sum_inductiveShortTerminal_le_of_later_power (L := 5*L)
    (by omega : 7 ≤ m) (by omega) (Or.inr hM) hp hpower hC
  have hK := mul_sum_largeMinimalBinaryKernel_le_of_later_power (L := 5*L) hm (by omega) hp hpower hC hz
  have hB := mul_sum_complementedBinaryKernelWindow_le_of_later_power hL hp hpower hC hmax
  have hZ := mul_sum_smallCenterBinaryKernelWindow_le_of_later_power hL hp hpower hC hmax
  have hR := mul_sum_lowRankSylowKernelWindow_le_of_later_power (L := 5*L) hm
    (by omega) hp hpower hC (by omega)
  have hsum := Nat.mul_le_mul_left (5*L) (sum_le_sum (s := I) (fun n _ => hrow n))
  simp only [sum_add_distrib,Nat.mul_add] at hsum
  apply Nat.le_of_mul_le_mul_left (c := 5) _ (by decide)
  rw [← Nat.mul_assoc]
  exact hsum.trans ((Nat.add_le_add hF (Nat.add_le_add hK
    (Nat.add_le_add hB (Nat.add_le_add hZ hR)))).trans_eq (by omega))

/-- The binary kernel families and the binary-heavy rows with a large normal odd subgroup. -/
def LaterPowerCountedFamily (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  InductiveBinaryKernelFamily m n G ∨ 5*m ≤ 7*n.factorization 2 ∧ HasLargeOddNormalSubgroup G

/-- Both counts fit the reserved allowance when the power bound starts no
later than half the comparison exponent. -/
theorem mul_sum_laterPowerCountedFamily_le {M C m L : ℕ}
    (hm : 1024 ≤ m) (hL : 256*(10*L) ≤ 2^m) (hp : FinitePointwise m)
    (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : 2*M ≤ m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerCountedFamily m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let F := InductiveBinaryKernelFamily m
  let O (n : ℕ) (G : FiniteGrp.{0}) := 5*m ≤ 7*n.factorization 2 ∧ HasLargeOddNormalSubgroup G
  have hrow (n : ℕ) : gWith (LaterPowerCountedFamily m n) n ≤ gWith (F n) n + gWith (O n) n := by
    let A : Fin 2 → FiniteGrp.{0} → Prop := ![F n,O n]
    have h := Higman.gWith_le_sum_of_order_cover A (n := n) (P := LaterPowerCountedFamily m n) (by
      rintro _ _ (h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩)
    simpa [A,Fin.sum_univ_two] using h
  have hF := mul_sum_inductiveBinaryKernelFamily_le_of_later_power (L := 2*L)
    (by omega) (by omega) hp hpower hC hM
  have hO : (2*L)*(∑ n ∈ I, gWith (O n) n) ≤ g (2^m) := by
    have hsum : (∑ n ∈ I, gWith (O n) n) =
        ∑ n ∈ I with 5*m ≤ 7*n.factorization 2, gWith HasLargeOddNormalSubgroup n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : 5*m ≤ 7*n.factorization 2
      · simp only [O, hn, true_and, ite_true]
      · simp [O, hn, gWith]
    rw [hsum]
    exact mul_sum_largeOddNormalSubgroup_binary_heavy_le hm (by omega)
      ((Nat.mul_le_mul_left (2*L) hC).trans (by omega)) hp hpower
  have hsum := Nat.mul_le_mul_left (2*L) (sum_le_sum (s := I) (fun n _ => hrow n))
  rw [sum_add_distrib,Nat.mul_add] at hsum
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  rw [← Nat.mul_assoc]
  exact hsum.trans ((Nat.add_le_add hF hO).trans_eq (by omega))

/-- The proved power bound reduces the strict comparison from seven to a
finite prefix and the weighted remainder outside these counted classes. -/
theorem sum_from_seven_of_critical_prefix_and_counted_remainder
    (hseed : FiniteCumulative 3162112)
    (hout : ∀ m, 3162112 ≤ m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (LaterPowerCountedFamily m) m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_counted_remainders powerUpperBound_finite_critical_endpoint
    (by decide) (by decide) (by decide) hseed LaterPowerCountedFamily
    (fun m hm hp => mul_sum_laterPowerCountedFamily_le (by omega)
      ((by decide : 256*(10*1024) ≤ 2^22).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      hp powerUpperBound_finite_critical_endpoint (by decide) (by omega)) hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_critical_prefix_and_counted_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_critical_prefix_and_counted_remainder
