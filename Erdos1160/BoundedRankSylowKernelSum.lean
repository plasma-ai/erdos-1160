module

public import Erdos1160.BoundedRankSylowKernelBudget
import Erdos1160.FixedKernelQuotientSum
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Nonsplit extension counts summed over quotient orders -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- A bounded normal binary kernel whose quotient Sylow subgroup has bounded generator rank. -/
def HasBoundedKernelAndSylowRank (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : Fin 55, 2 ≤ (r:ℕ) ∧ ∃ N : Subgroup G, ∃ _ : N.Normal,
    Nat.card N = 2^(r:ℕ) ∧ HasBoundedSylowGeneratorRank ((m-(r:ℕ))/10) (FiniteGrp.of (G ⧸ N))

private def boundedRankKernelRow (m r n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  2 ≤ r ∧ 2^r ∣ n ∧ HasBoundedRankSylowKernelOrders ((m-r)/10) r (n/2^r) G

private theorem gWith_boundedRankKernel_le_sum (m n : ℕ) :
    gWith (HasBoundedKernelAndSylowRank m) n ≤ ∑ r : Fin 55, gWith (boundedRankKernelRow m r n) n := by
  apply Higman.gWith_le_sum_of_order_cover
  rintro G hG ⟨r,hr,N,hN,hcard,hc⟩
  let : N.Normal := hN
  have hprod : 2^(r:ℕ) * Nat.card (G ⧸ N) = n := by
    rw [←hcard,mul_comm,←N.card_eq_card_quotient_mul_card_subgroup,hG]
  refine ⟨r,hr,⟨_,hprod.symm⟩,FiniteGrp.of (G ⧸ N),?_,hc,FiniteGrp.of N,hcard,
    ⟨extensionOfQuotient N (MulEquiv.refl _)⟩⟩
  change Nat.card (G ⧸ N) = n / 2^(r:ℕ)
  rw [←hprod,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

private theorem boundedRankKernelRow_zero_of_not_dvd {m r n : ℕ} (hd : ¬ 2^r ∣ n) :
    gWith (boundedRankKernelRow m r n) n = 0 := by
  have h (G : FiniteGrp.{0}) : ¬ boundedRankKernelRow m r n G := fun h => hd h.2.1
  simp [gWith,h]

private theorem boundedRankKernelRow_le_quotient {m r z n : ℕ} (he : r+z=m) (hnm : n<2^m)
    (hd : 2^r ∣ n) :
    gWith (boundedRankKernelRow m r n) n ≤
      (g (2^r)*2^(r^2*z+r*sylowRelatorBudget (z/10) z))*g (n/2^r) := by
  have hn : 2^r*(n/2^r)=n := Nat.mul_div_cancel' hd
  have hvz : n/2^r ≤ 2^z := by
    apply (Nat.div_le_div_right hnm.le).trans_eq
    rw [←he,pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hk := Higman.gWith_le_of_order_cover (P := boundedRankKernelRow m r n)
    (Q := HasBoundedRankSylowKernelOrders ((m-r)/10) r (n/2^r)) (n := n) (fun _ _ h => h.2.2)
  have hrow := gWith_boundedRankSylowKernelOrders_le (r := r) (D := z/10) hvz (Nat.div_le_self ..)
  have hzr : m-r=z := by omega
  rw [hzr] at hk
  rw [hn] at hrow
  exact (hk.trans hrow).trans_eq (by ring)

private theorem weighted_boundedRankKernelRow_le {M C m L : ℕ} (hm : 2048 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16)
    (hM : M≤m-54+1) (r : Fin 55) :
    (55*L)*(∑ n ∈ Ico 1 (2^m), gWith (boundedRankKernelRow m r n) n) ≤ g (2^m) := by
  by_cases hr : 2 ≤ (r:ℕ)
  · let z := m-(r:ℕ)
    have he : (r:ℕ)+z=m := by dsimp [z]; omega
    have hmz : 2^m=2^(r:ℕ)*2^z := by rw [←congrArg (fun j : ℕ => 2^j) he,pow_add]
    have h := sum_le_mul_g_of_fixed_kernel_quotient_orders (d := 2^(r:ℕ)) (B :=
      g (2^(r:ℕ))*2^((r:ℕ)^2*z+(r:ℕ)*sylowRelatorBudget (z/10) z)) (show 11 ≤ z by dsimp [z]; omega)
      (show z<m by dsimp [z]; omega) hmz.le hp (fun n => gWith (boundedRankKernelRow m r n) n)
      (fun _ hd => boundedRankKernelRow_zero_of_not_dvd hd) (by
        intro v _ hv
        have hn : 2^(r:ℕ)*v < 2^m := hmz ▸ Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos _)
        have hw := boundedRankKernelRow_le_quotient he hn (dvd_mul_right _ v)
        simpa only [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] using hw)
    exact (Nat.mul_le_mul_left _ h).trans
      (scaled_boundedRankSylowKernelBudget_of_later_power hm he hr (by omega) hL hpower hC (by dsimp [z]; omega))
  · have h (n : ℕ) (G : FiniteGrp.{0}) : ¬ boundedRankKernelRow m r n G := fun h => hr h.1
    simp [gWith,h]

/-- Sum over all ambient orders and all bounded binary kernel exponents using the
strict cumulative comparison at each smaller quotient exponent. -/
theorem mul_sum_boundedRankSylowKernel_le_of_later_power {M C m L : ℕ} (hm : 2048 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤m-54+1) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasBoundedKernelAndSylowRank m) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  apply Nat.le_of_mul_le_mul_left (c := 55) _ (by decide)
  calc
    _ = (55*L)*(∑ n ∈ I, gWith (HasBoundedKernelAndSylowRank m) n) := by ring
    _ ≤ (55*L)*(∑ n ∈ I, ∑ r : Fin 55, gWith (boundedRankKernelRow m r n) n) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun n _ => gWith_boundedRankKernel_le_sum m n))
    _ = ∑ r : Fin 55, (55*L)*(∑ n ∈ I, gWith (boundedRankKernelRow m r n) n) := by rw [sum_comm,mul_sum]
    _ ≤ ∑ _ : Fin 55, g (2^m) := sum_le_sum (fun r _ => weighted_boundedRankKernelRow_le hm hL hp hpower hC hM r)
    _ = _ := by simp

/-- Sum over all ambient orders and all bounded binary kernel exponents using the
strict cumulative comparison at each smaller quotient exponent. -/
theorem mul_sum_boundedRankSylowKernel_le {m L : ℕ} (hm : 2048 ≤ m) (hL : L ≤ 2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasBoundedKernelAndSylowRank m) n) ≤ g (2^m) := by
  exact mul_sum_boundedRankSylowKernel_le_of_later_power hm hL hp hpower (by decide) (by omega)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_boundedRankSylowKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_boundedRankSylowKernel_le

/-- info: 'Erdos1160.mul_sum_boundedRankSylowKernel_le_of_later_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_boundedRankSylowKernel_le_of_later_power
