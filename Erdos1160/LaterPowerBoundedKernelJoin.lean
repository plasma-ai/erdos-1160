module

public import Erdos1160.LaterPowerInductiveBinaryKernelJoin
public import Erdos1160.SmallSplitKernelCount
public import Erdos1160.BoundedSmallCenterKernelSum
public import Erdos1160.BoundedRankSylowKernelSum
import all Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Bounded binary kernels in the later-power induction -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Finset

/-- The later-power families together with the bounded split and nonsplit kernels. -/
def LaterPowerBoundedKernelFamily (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  LaterPowerCountedFamily m n G ∨ HasSmallComplementedBinaryKernel G ∨
    HasBoundedSmallCenterKernel G ∨ HasBoundedKernelAndSylowRank m G

/-- The cumulative prefix pays the choice of quotient order for the bounded kernels. -/
theorem mul_sum_laterPowerBoundedKernelFamily_le_of_40430_le {M C m L : ℕ}
    (hm : 40430≤m) (hL : 256*(40*L)≤2^m) (hL' : 3456*L≤2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : 2*M≤m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerBoundedKernelFamily m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let A (n : ℕ) : Fin 4 → FiniteGrp.{0} → Prop :=
    ![LaterPowerCountedFamily m n,HasSmallComplementedBinaryKernel,
      HasBoundedSmallCenterKernel,HasBoundedKernelAndSylowRank m]
  have hrow (n : ℕ) : gWith (LaterPowerBoundedKernelFamily m n) n ≤ ∑ i, gWith (A n i) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro _ _ (h | h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have hbound (i : Fin 4) : (4*L)*(∑ n ∈ I, gWith (A n i) n) ≤ g (2^m) := by
    fin_cases i
    · exact mul_sum_laterPowerCountedFamily_le (by omega) (by omega)
        (finitePointwise_of_finiteCumulative hp) hpower hC hM
    · exact mul_sum_smallComplementedBinaryKernel_le_of_355_le (by omega) (by omega) hC (by omega) hp hpower
    · exact mul_sum_boundedSmallCenterKernel_le_of_later_power_of_40430_le hm (by omega) hp hpower hC (by omega)
    · exact mul_sum_boundedRankSylowKernel_le_of_later_power (by omega) (by omega) hp hpower hC (by omega)
  have hsum := Nat.mul_le_mul_left (4*L) (sum_le_sum (s := I) (fun n _ => hrow n))
  apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
  calc
    _ = (4*L)*(∑ n ∈ I, gWith (LaterPowerBoundedKernelFamily m n) n) := (Nat.mul_assoc ..).symm
    _ ≤ (4*L)*(∑ n ∈ I, ∑ i, gWith (A n i) n) := hsum
    _ = ∑ i, (4*L)*(∑ n ∈ I, gWith (A n i) n) := by rw [sum_comm,mul_sum]
    _ ≤ ∑ _ : Fin 4, g (2^m) := sum_le_sum (fun i _ => hbound i)
    _ = _ := by simp

theorem mul_sum_laterPowerBoundedKernelFamily_le_of_60054_le {M C m L : ℕ}
    (hm : 60054≤m) (hL : 256*(40*L)≤2^m) (hL' : 3456*L≤2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : 2*M≤m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerBoundedKernelFamily m n) n) ≤ g (2^m) :=
  mul_sum_laterPowerBoundedKernelFamily_le_of_40430_le (by omega) hL hL' hp hpower hC hM

theorem mul_sum_laterPowerBoundedKernelFamily_le {M C m L : ℕ}
    (hm : 65536≤m) (hL : 256*(40*L)≤2^m) (hL' : 3456*L≤2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : 2*M≤m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerBoundedKernelFamily m n) n) ≤ g (2^m) :=
  mul_sum_laterPowerBoundedKernelFamily_le_of_60054_le (by omega) hL hL' hp hpower hC hM

/-- The finite prefix and the weighted complement of the enlarged family imply the strict comparison. -/
theorem sum_from_seven_of_later_power_and_bounded_kernel_remainder_of_40430_le {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C≤16) (hT : 40430≤T) (hM : 2*M≤T)
    (hseed : FiniteCumulative T)
    (hout : ∀ m, T≤m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt (LaterPowerBoundedKernelFamily m) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) := by
  refine sum_from_seven_of_later_power_and_counted_remainders_of_prefix hpower hC
    (by omega) (by omega) hseed LaterPowerBoundedKernelFamily ?_ hout
  intro m hm hp
  exact mul_sum_laterPowerBoundedKernelFamily_le_of_40430_le (by omega)
    ((by decide : 256*(40*1024)≤2^24).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    ((by decide : 3456*1024≤2^22).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    hp hpower hC (by omega)

theorem sum_from_seven_of_later_power_and_bounded_kernel_remainder_of_60054_le {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C≤16) (hT : 60054≤T) (hM : 2*M≤T)
    (hseed : FiniteCumulative T)
    (hout : ∀ m, T≤m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt (LaterPowerBoundedKernelFamily m) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_bounded_kernel_remainder_of_40430_le hpower hC (by omega) hM hseed hout

theorem sum_from_seven_of_later_power_and_bounded_kernel_remainder {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C≤16) (hT : 65536≤T) (hM : 2*M≤T)
    (hseed : FiniteCumulative T)
    (hout : ∀ m, T≤m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt (LaterPowerBoundedKernelFamily m) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_bounded_kernel_remainder_of_60054_le hpower hC (by omega) hM hseed hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_later_power_and_bounded_kernel_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_later_power_and_bounded_kernel_remainder
