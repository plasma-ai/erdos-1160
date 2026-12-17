module

public import Erdos1160.BoundedSmallCenterKernelBudget
import Erdos1160.FixedKernelQuotientSum
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Nonsplit extension counts summed over quotient orders -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The center exponent allowed by the strict quadratic comparison for a bounded kernel. -/
def boundedKernelCenterCap (r : ℕ) := (4*(r-1)-1)/9

/-- Groups admitting a normal binary kernel of bounded order and small center. -/
def HasBoundedSmallCenterKernel (G : FiniteGrp.{0}) : Prop :=
  ∃ r : Fin 55, 4 ≤ (r:ℕ) ∧ ∃ N : Subgroup G, N.Normal ∧
    Nat.card N = 2^(r:ℕ) ∧ Nat.card (center N) ≤ 2^boundedKernelCenterCap r

private def boundedKernelRow (r n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  4 ≤ r ∧ 2^r ∣ n ∧ HasSmallCenterKernelOrders r (boundedKernelCenterCap r) (n/2^r) G

private theorem gWith_boundedKernel_le_sum (n : ℕ) :
    gWith HasBoundedSmallCenterKernel n ≤ ∑ r : Fin 55, gWith (boundedKernelRow r n) n := by
  apply Higman.gWith_le_sum_of_order_cover
  rintro G hG ⟨r,hr,N,hN,hcard,hc⟩
  let : N.Normal := hN
  have hprod : 2^(r:ℕ) * Nat.card (G ⧸ N) = n := by
    rw [←hcard,mul_comm,←N.card_eq_card_quotient_mul_card_subgroup,hG]
  refine ⟨r,hr,⟨_,hprod.symm⟩,FiniteGrp.of N,hcard,hc,FiniteGrp.of (G ⧸ N),?_,
    ⟨extensionOfQuotient N (MulEquiv.refl _)⟩⟩
  change Nat.card (G ⧸ N) = n / 2^(r:ℕ)
  rw [←hprod,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

private theorem boundedKernelRow_zero_of_not_dvd {r n : ℕ} (hd : ¬ 2^r ∣ n) :
    gWith (boundedKernelRow r n) n = 0 := by
  have h (G : FiniteGrp.{0}) : ¬ boundedKernelRow r n G := fun h => hd h.2.1
  simp [gWith,h]

private theorem boundedKernelRow_le_quotient {m r z n : ℕ} (he : r+z=m) (hnm : n<2^m)
    (hd : 2^r ∣ n) :
    gWith (boundedKernelRow r n) n ≤
      (g (2^r)*2^(r^2*z+boundedKernelCenterCap r*(z+1).choose 2))*g (n/2^r) := by
  have hn : 2^r*(n/2^r)=n := Nat.mul_div_cancel' hd
  have hvz : n/2^r ≤ 2^z := by
    apply (Nat.div_le_div_right hnm.le).trans_eq
    rw [←he,pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hk := Higman.gWith_le_of_order_cover (P := boundedKernelRow r n)
    (Q := HasSmallCenterKernelOrders r (boundedKernelCenterCap r) (n/2^r)) (n := n) (fun _ _ h => h.2.2)
  have hrow := gWith_smallCenterKernelOrders_le (r := r) (c := boundedKernelCenterCap r) hvz
  rw [hn] at hrow
  exact (hk.trans hrow).trans_eq (by ring)

private theorem weighted_boundedKernelRow_le {M C m L : ℕ} (hm : 40430 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16)
    (hM : M≤m-54+1) (r : Fin 55) :
    (55*L)*(∑ n ∈ Ico 1 (2^m), gWith (boundedKernelRow r n) n) ≤ g (2^m) := by
  by_cases hr : 4 ≤ (r:ℕ)
  · let z := m-(r:ℕ)
    have he : (r:ℕ)+z=m := by dsimp [z]; omega
    have hc : 9*boundedKernelCenterCap r < 4*((r:ℕ)-1) := by unfold boundedKernelCenterCap; omega
    have hmz : 2^m=2^(r:ℕ)*2^z := by rw [←congrArg (fun j : ℕ => 2^j) he,pow_add]
    have h := sum_le_mul_g_of_fixed_kernel_quotient_orders (d := 2^(r:ℕ)) (B :=
      g (2^(r:ℕ))*2^((r:ℕ)^2*z+boundedKernelCenterCap r*(z+1).choose 2)) (show 11 ≤ z by dsimp [z]; omega)
      (show z<m by dsimp [z]; omega) hmz.le hp (fun n => gWith (boundedKernelRow r n) n)
      (fun _ hd => boundedKernelRow_zero_of_not_dvd hd) (by
        intro v _ hv
        have hn : 2^(r:ℕ)*v < 2^m := hmz ▸ Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos _)
        have hw := boundedKernelRow_le_quotient he hn (dvd_mul_right _ v)
        simpa only [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] using hw)
    exact (Nat.mul_le_mul_left _ h).trans
      (scaled_boundedSmallCenterKernelBudget_of_later_power_of_40430_le hm he hr (by omega) hc hL hpower hC (by dsimp [z]; omega))
  · have h (n : ℕ) (G : FiniteGrp.{0}) : ¬ boundedKernelRow r n G := fun h => hr h.1
    simp [gWith,h]

/-- Sum over all ambient orders and all bounded binary kernel exponents using the
strict cumulative comparison at each smaller quotient exponent. -/
theorem mul_sum_boundedSmallCenterKernel_le_of_later_power_of_40430_le {M C m L : ℕ} (hm : 40430 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤m-54+1) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasBoundedSmallCenterKernel n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  apply Nat.le_of_mul_le_mul_left (c := 55) _ (by decide)
  calc
    _ = (55*L)*(∑ n ∈ I, gWith HasBoundedSmallCenterKernel n) := by ring
    _ ≤ (55*L)*(∑ n ∈ I, ∑ r : Fin 55, gWith (boundedKernelRow r n) n) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun n _ => gWith_boundedKernel_le_sum n))
    _ = ∑ r : Fin 55, (55*L)*(∑ n ∈ I, gWith (boundedKernelRow r n) n) := by rw [sum_comm,mul_sum]
    _ ≤ ∑ _ : Fin 55, g (2^m) := sum_le_sum (fun r _ => weighted_boundedKernelRow_le hm hL hp hpower hC hM r)
    _ = _ := by simp

theorem mul_sum_boundedSmallCenterKernel_le_of_later_power_of_60054_le {M C m L : ℕ} (hm : 60054 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤m-54+1) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasBoundedSmallCenterKernel n) ≤ g (2^m) :=
  mul_sum_boundedSmallCenterKernel_le_of_later_power_of_40430_le (by omega) hL hp hpower hC hM

theorem mul_sum_boundedSmallCenterKernel_le_of_later_power {M C m L : ℕ} (hm : 65536 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤m-54+1) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasBoundedSmallCenterKernel n) ≤ g (2^m) :=
  mul_sum_boundedSmallCenterKernel_le_of_later_power_of_60054_le (by omega) hL hp hpower hC hM

/-- Sum over all ambient orders and all bounded binary kernel exponents using the
strict cumulative comparison at each smaller quotient exponent. -/
theorem mul_sum_boundedSmallCenterKernel_le {m L : ℕ} (hm : 65536 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith HasBoundedSmallCenterKernel n) ≤ g (2^m) := by
  exact mul_sum_boundedSmallCenterKernel_le_of_later_power hm hL hp hpower (by decide) (by omega)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_boundedSmallCenterKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_boundedSmallCenterKernel_le

/-- info: 'Erdos1160.mul_sum_boundedSmallCenterKernel_le_of_later_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_boundedSmallCenterKernel_le_of_later_power
