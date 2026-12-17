module

public import Erdos1160.InductiveSmallCenterKernelWindow
import Erdos1160.LaterPowerBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The cumulative charge for binary kernels with small center -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Groups with a normal binary subgroup in the size interval whose center has small order. -/
def HasSmallCenterBinaryKernelInWindow (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 55 ≤ r ∧ 9*r ≤ m ∧ ∃ N : Subgroup G, N.Normal ∧
    Nat.card N = 2^r ∧ Nat.card (Subgroup.center N) ≤ 2^((r:ℕ)/8)

/-- The quotient types, actions, and central relators for all kernels in the interval fit
one weighted dyadic allowance, summed over kernel exponents and over group orders. -/
theorem mul_sum_smallCenterBinaryKernelWindow_le_of_later_power {M C m L : ℕ} (hL : 256*L ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound M C) (hC : C ≤ 16)
    (hM : M ≤ max 56 (m/2+1)) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasSmallCenterBinaryKernelInWindow m) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let Q (n : ℕ) (r : Fin (m+1)) (G : FiniteGrp.{0}) :=
    55 ≤ (r:ℕ) ∧ 9*(r:ℕ) ≤ m ∧ 2^(r:ℕ) ∣ n ∧
      HasSmallCenterKernelOrders r ((r:ℕ)/8) (n / 2^(r:ℕ)) G
  have hcover (n : ℕ) : gWith (HasSmallCenterBinaryKernelInWindow m) n ≤ ∑ r, gWith (Q n r) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G hG ⟨r,hr,hrm,N,hN,hcard,hc⟩
    let : N.Normal := hN
    have hprod : 2^r * Nat.card (G ⧸ N) = n := by
      rw [←hcard,mul_comm,←N.card_eq_card_quotient_mul_card_subgroup,hG]
    refine ⟨⟨r,by omega⟩,hr,hrm,⟨_,hprod.symm⟩,FiniteGrp.of N,hcard,hc,
      FiniteGrp.of (G ⧸ N),?_,⟨extensionOfQuotient N (MulEquiv.refl _)⟩⟩
    change Nat.card (G ⧸ N) = n / 2^r
    rw [←hprod,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hrow (n : ℕ) (hn : n ∈ I) (r : Fin (m+1)) :
      L*2^(2*m)*gWith (Q n r) n ≤ g (2^m) := by
    obtain ⟨hnpos,hnm⟩ := mem_Ico.mp hn
    by_cases h : 55 ≤ (r:ℕ) ∧ 9*(r:ℕ) ≤ m ∧ 2^(r:ℕ) ∣ n
    · obtain ⟨hr,hrm,hd⟩ := h
      have he : 2^(r:ℕ)*(n/2^(r:ℕ)) = n := Nat.mul_div_cancel' hd
      have hv : 0<n/2^(r:ℕ) := by
        by_contra! hzero
        rw [Nat.eq_zero_of_le_zero hzero,mul_zero] at he
        omega
      let z := m-(r:ℕ)
      have hm : (r:ℕ)+z=m := by dsimp [z]; omega
      have hvz : n/2^(r:ℕ) ≤ 2^z := by
        apply (Nat.div_le_div_right hnm.le).trans_eq
        rw [←congrArg (fun k : ℕ => 2^k) hm,pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      have hc := Higman.gWith_le_of_order_cover (P := Q n r)
        (Q := HasSmallCenterKernelOrders r ((r:ℕ)/8) (n/2^(r:ℕ))) (n := n) (fun _ _ h => h.2.2.2)
      have hh := scaled_gWith_smallCenterKernelOrders_le_of_later_power hm hr (by dsimp [z]; omega)
        (Nat.mul_div_le (r:ℕ) 8) hv hvz hL hp hpower hC
          (hM.trans (max_le (by dsimp [z]; omega) (by dsimp [z]; omega)))
      rw [he] at hh
      exact (Nat.mul_le_mul_left _ hc).trans hh
    · have hc (G : FiniteGrp.{0}) : ¬ Q n r G := by
        rintro ⟨hr,hrm,hd,_⟩
        exact h ⟨hr,hrm,hd⟩
      simp [gWith,hc]
  apply Nat.le_of_mul_le_mul_left (c := 2^(2*m)) _ (Nat.two_pow_pos _)
  calc
    _ = ∑ n ∈ I, L*2^(2*m)*gWith (HasSmallCenterBinaryKernelInWindow m) n := by
      rw [←mul_sum]; ring
    _ ≤ ∑ _ ∈ I, (m+1)*g (2^m) := by
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ L*2^(2*m)*(∑ r, gWith (Q n r) n) := Nat.mul_le_mul_left _ (hcover n)
        _ = ∑ r, L*2^(2*m)*gWith (Q n r) n := mul_sum ..
        _ ≤ ∑ _ : Fin (m+1), g (2^m) := sum_le_sum (fun r _ => hrow n hn r)
        _ = _ := by simp
    _ = I.card*((m+1)*g (2^m)) := by simp
    _ ≤ 2^m*(2^m*g (2^m)) := Nat.mul_le_mul (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)
      (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
    _ = _ := by rw [two_mul m,pow_add,mul_assoc]

/-- The power bound beginning at 56 supplies the kernel-window estimate. -/
theorem mul_sum_smallCenterBinaryKernelWindow_le {m L : ℕ} (hL : 256*L ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasSmallCenterBinaryKernelInWindow m) n) ≤ g (2^m) :=
  mul_sum_smallCenterBinaryKernelWindow_le_of_later_power hL hp hpower le_rfl (le_max_left _ _)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_smallCenterBinaryKernelWindow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_smallCenterBinaryKernelWindow_le
