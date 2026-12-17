module

public import Erdos1160.RankSylowKernelWindow
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The cumulative charge for binary kernels with low-rank Sylow quotients -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Groups with a normal binary subgroup in the size interval whose quotient Sylow subgroup
has at most one generator for every eight bits of the remaining order bound. -/
def HasLowRankSylowKernelInWindow (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r : ℕ, 55 ≤ r ∧ 9*r ≤ m ∧ ∃ N : Subgroup G,
    Nat.card N = 2^r ∧ ∃ _ : N.Normal, HasBoundedSylowGeneratorRank ((m-r)/8) (FiniteGrp.of (G ⧸ N))

/-- A rank bound measured against the actual binary valuation of the quotient
also gives membership in the weighted family. -/
theorem hasLowRankSylowKernelInWindow_of_quotient_rank {m r : ℕ} {G : FiniteGrp.{0}}
    (hr : 55 ≤ r) (hm : 9*r ≤ m) (hG : Nat.card G < 2^m)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 2^r) (P : Sylow 2 (G ⧸ N))
    (hd : 8*Group.rank P ≤ (Nat.card (G ⧸ N)).factorization 2) :
    HasLowRankSylowKernelInWindow m G := by
  have hmul : 2^r*Nat.card (G ⧸ N) < 2^r*2^(m-r) := by
    rw [←pow_add, Nat.add_sub_of_le (by omega : r ≤ m), ← hN, ← N.index_eq_card, N.card_mul_index]
    exact hG
  have hq := Nat.lt_of_mul_lt_mul_left hmul
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.ordProj_le 2 (Nat.card_pos (α := G ⧸ N)).ne').trans_lt hq)
  have hrank : Group.rank P ≤ (m-r)/8 := by omega
  exact ⟨r, hr, hm, N, hN, inferInstance, P, hrank⟩

/-- The quotient types, actions, and Sylow presentation relators for all kernels in the interval fit
one weighted dyadic allowance, summed over kernel exponents and over group orders. -/
theorem mul_sum_lowRankSylowKernelWindow_le_of_multiplicity {m L a : ℕ} (hL : 256*L ≤ 2^m)
    (ha : a*(m+1) ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    (a*L)*(∑ n ∈ Ico 1 (2^m), gWith (HasLowRankSylowKernelInWindow m) n) ≤ g (2^m) := by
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
        (Q := HasBoundedRankSylowKernelOrders ((m-(r:ℕ))/8) r (n/2^(r:ℕ))) (n := n) (fun _ _ h => h.2.2.2)
      have hh := scaled_gWith_boundedRankSylowKernelOrders_le hm hr (by dsimp [z]; omega) hv hvz hL hp hpower
      rw [he] at hh
      exact (Nat.mul_le_mul_left _ hc).trans hh
    · have hc (G : FiniteGrp.{0}) : ¬ Q n r G := by
        rintro ⟨hr,hrm,hd,_⟩
        exact h ⟨hr,hrm,hd⟩
      simp [gWith,hc]
  apply Nat.le_of_mul_le_mul_left (c := 2^(2*m)) _ (Nat.two_pow_pos _)
  calc
    _ = a*(∑ n ∈ I, L*2^(2*m)*gWith (HasLowRankSylowKernelInWindow m) n) := by
      rw [←mul_sum]; ring
    _ ≤ a*(∑ _ ∈ I, (m+1)*g (2^m)) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ L*2^(2*m)*(∑ r, gWith (Q n r) n) := Nat.mul_le_mul_left _ (hcover n)
        _ = ∑ r, L*2^(2*m)*gWith (Q n r) n := mul_sum ..
        _ ≤ ∑ _ : Fin (m+1), g (2^m) := sum_le_sum (fun r _ => hrow n hn r)
        _ = _ := by simp
    _ = I.card*((a*(m+1))*g (2^m)) := by simp; ring
    _ ≤ 2^m*(2^m*g (2^m)) := Nat.mul_le_mul (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)
      (Nat.mul_le_mul_right _ ha)
    _ = _ := by rw [two_mul m,pow_add,mul_assoc]

/-- Summing over the available kernel exponents costs at most the cutoff order. -/
theorem mul_sum_lowRankSylowKernelWindow_le {m L : ℕ} (hL : 256*L ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (HasLowRankSylowKernelInWindow m) n) ≤ g (2^m) := by
  simpa only [one_mul] using mul_sum_lowRankSylowKernelWindow_le_of_multiplicity
    (a := 1) hL (by rw [one_mul]; exact Nat.lt_two_pow_self) hp hpower

end Erdos1160

/-- info: 'Erdos1160.mul_sum_lowRankSylowKernelWindow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_lowRankSylowKernelWindow_le
