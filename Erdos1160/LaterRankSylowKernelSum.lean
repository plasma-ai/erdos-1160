module

public import Erdos1160.LaterRankSylowKernel
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The weighted low-rank Sylow quotient bound with a later power estimate -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The quotient types, actions, and Sylow presentation relators for all kernels in the interval fit
one weighted dyadic allowance, summed over kernel exponents and over group orders. -/
theorem mul_sum_lowRankSylowKernelWindow_le_of_later_power {m L M C : ℕ} (hm₀ : 256 ≤ m) (hL : 16*L ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : M ≤ m - m/9 + 1) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasLowRankSylowKernelInWindow m) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let Q (n : ℕ) (r : Fin (m+1)) (G : FiniteGrp.{0}) :=
    55 ≤ (r:ℕ) ∧ 9*(r:ℕ) ≤ m ∧ 2^(r:ℕ) ∣ n ∧
      HasBoundedRankSylowKernelOrders ((m-(r:ℕ))/8) r (n / 2^(r:ℕ)) G
  have hcover (n : ℕ) : gWith (HasLowRankSylowKernelInWindow m) n ≤ ∑ r, gWith (Q n r) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G hG ⟨r,hr,hrm,N,hcard,hN,hc⟩
    let : N.Normal := hN
    have hprod : 2^r * Nat.card (G ⧸ N) = n := by
      rw [←hcard,mul_comm,←N.card_eq_card_quotient_mul_card_subgroup,hG]
    refine ⟨⟨r,by omega⟩,hr,hrm,⟨_,hprod.symm⟩,FiniteGrp.of (G ⧸ N),?_,hc,
      FiniteGrp.of N,hcard,⟨extensionOfQuotient N (MulEquiv.refl _)⟩⟩
    change Nat.card (G ⧸ N) = n / 2^r
    rw [←hprod,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hrow (n : ℕ) (hn : n ∈ I) (r : Fin (m+1)) :
      L*2^(m+m/4)*gWith (Q n r) n ≤ g (2^m) := by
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
        (Q := HasBoundedRankSylowKernelOrders ((m-(r:ℕ))/8) r (n/2^(r:ℕ))) (n := n) (fun _ _ h => h.2.2.2)
      have hMz : M ≤ z+1 := by dsimp [z]; omega
      have hh := scaled_gWith_lowRankSylowKernelOrders_le_of_later_power hm hr (by dsimp [z]; omega)
        hv hvz hL hp hpower hC hMz
      rw [he] at hh
      exact (Nat.mul_le_mul_left _ hc).trans hh
    · have hc (G : FiniteGrp.{0}) : ¬ Q n r G := by
        rintro ⟨hr,hrm,hd,_⟩
        exact h ⟨hr,hrm,hd⟩
      simp [gWith,hc]
  have hcard : m+1 ≤ 2^(m/4) := by
    have hpow (k : ℕ) : 4*((6+k)+1) ≤ 2^(6+k) := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 6+(k+1)=(6+k)+1 by omega, pow_succ]
        omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 6 ≤ m/4 by omega)
    exact (show m+1 ≤ 4*((6+k)+1) by omega).trans (by rw [hk]; exact hpow k)
  apply Nat.le_of_mul_le_mul_left (c := 2^(m+m/4)) _ (Nat.two_pow_pos _)
  calc
    _ = ∑ n ∈ I, L*2^(m+m/4)*gWith (HasLowRankSylowKernelInWindow m) n := by
      rw [←mul_sum]; ring
    _ ≤ ∑ _ ∈ I, (m+1)*g (2^m) := by
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ L*2^(m+m/4)*(∑ r, gWith (Q n r) n) := Nat.mul_le_mul_left _ (hcover n)
        _ = ∑ r, L*2^(m+m/4)*gWith (Q n r) n := mul_sum ..
        _ ≤ ∑ _ : Fin (m+1), g (2^m) := sum_le_sum (fun r _ => hrow n hn r)
        _ = _ := by simp
    _ = I.card*((m+1)*g (2^m)) := by simp
    _ ≤ 2^m*(2^(m/4)*g (2^m)) := Nat.mul_le_mul (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)
      (Nat.mul_le_mul_right _ hcard)
    _ = _ := by rw [pow_add,mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.mul_sum_lowRankSylowKernelWindow_le_of_later_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_lowRankSylowKernelWindow_le_of_later_power
