module

public import Erdos1160.SolvableChiefFactorRecurrence
public import Erdos1160.Hypotheses
import Erdos1160.HigmanBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A weighted count for large minimal normal elementary abelian 2-subgroups -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The minimal normal binary subgroup has at least half the exponent of the cutoff. -/
def LargeMinimalBinaryKernelClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ r ∈ Icc 1 m, m ≤ 2*r ∧ ∃ q, 2^r*q = n ∧
    HasElementaryChiefFactorWithQuotient (fun _ => True) 2 r q G

private def largeMinimalBinaryKernelAtRank (m n r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  m ≤ 2*r ∧ 2^r ∣ n ∧ HasElementaryChiefFactorWithQuotient (fun _ => True) 2 r (n/2^r) G

private theorem quotient_count_le {M C m q : ℕ} (hm : 256 ≤ m) (hq : 0 < q)
    (hqk : q < 2^(m/2)) (hp : FinitePointwise m) (hpower : PowerUpperBound M C)
    (hC : C ≤ 16) (hM : M ≤ m/2+1) :
    (g q : ℝ) ≤ (2 : ℝ)^(4+(m:ℝ)^3/108) := by
  let k := m/2
  have hg := hp k (by dsimp [k]; omega) (by dsimp [k]; omega) q hq hqk
  have hkr : 2*(k:ℝ) ≤ m := by exact_mod_cast (show 2*k ≤ m by dsimp [k]; omega)
  have hc := pow_le_pow_left₀ (show 0 ≤ 2*(k:ℝ) by positivity) hkr 3
  have he : higmanExponent (k+1)-(k:ℝ) ≤ (m:ℝ)^3/108 := by
    dsimp [higmanExponent]
    push_cast
    nlinarith only [hc, sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ (g (2^k) : ℝ) := by exact_mod_cast hg
    _ ≤ (C:ℝ)*2^(higmanExponent (k+1)-(k:ℝ)) := hpower k hM
    _ ≤ (16 : ℝ)*2^(higmanExponent (k+1)-(k:ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
    _ = (2 : ℝ)^(4+(higmanExponent (k+1)-(k:ℝ))) := by
      rw [Real.rpow_add (by norm_num)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem action_bits_le {m r z q : ℕ} (hm : r+z = m) (hr : m ≤ 2*r)
    (hq : 0 < q) (hqz : q < 2^z) :
    r * (q.factorization 2 + 1).choose 2 ≤ m^3/16 := by
  let u := q.factorization 2
  have hu : u < z := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.ordProj_le 2 hq.ne').trans_lt hqz)
  have hchoose : 2*((u+1).choose 2) ≤ z*z := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul := Nat.mul_le_mul (show u+1 ≤ z by omega) hu.le
    omega
  have hrs : 4*r*z ≤ m^2 := by
    rw [← hm]
    nlinarith only [sq_nonneg ((r:ℤ)-z), show (0:ℤ) ≤ r by positivity, show (0:ℤ) ≤ z by positivity]
  have hmul := Nat.mul_le_mul hrs (show 2*z ≤ m by omega)
  have hcube : 8*r*(z*z) ≤ m^3 := by
    convert hmul using 1 <;> ring
  have hcost := Nat.mul_le_mul_left (8*r) hchoose
  have hcost' : 16*(r*((u+1).choose 2)) ≤ m^3 := by
    convert hcost.trans hcube using 1
    ring
  change r*((u+1).choose 2) ≤ m^3/16
  omega

private theorem large_minimal_binary_kernel_gap {m : ℕ} (hm : 256 ≤ m) :
    4*(m:ℝ)+4+(m:ℝ)^3/108+(m:ℝ)^3/16 ≤ higmanExponent m := by
  have hmr : (256:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := mul_nonneg (sub_nonneg.mpr hmr) (sq_nonneg (m:ℝ))
  have h₂ := mul_nonneg (sub_nonneg.mpr hmr) (Nat.cast_nonneg (α := ℝ) m)
  dsimp [higmanExponent]
  nlinarith only [hmr,h₁,h₂]

private theorem scaled_gWith_largeMinimalBinaryKernelAtRank_le {M C m n r L : ℕ} (hm : 256 ≤ m)
    (hn : 0 < n) (hnm : n < 2^m) (hr : 0 < r) (hrm : r ≤ m) (hL : L ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : M ≤ m/2+1) :
    L*2^(2*m)*gWith (largeMinimalBinaryKernelAtRank m n r) n ≤ g (2^m) := by
  by_cases h : m ≤ 2*r ∧ 2^r ∣ n
  · let z := m-r
    let q := n/2^r
    have he : 2^r*q = n := Nat.mul_div_cancel' h.2
    have hq : 0 < q := by
      by_contra hq
      rw [Nat.eq_zero_of_not_pos hq, mul_zero] at he
      exact hn.ne' he.symm
    have hrz : r+z = m := by dsimp [z]; omega
    have hqz : q < 2^z := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^r)
      rw [he,← pow_add,hrz]
      exact hnm
    have hqk := hqz.trans_le (Nat.pow_le_pow_right Nat.two_pos (show z ≤ m/2 by dsimp [z]; omega))
    have hqm := hqk.le.trans (Nat.pow_le_pow_right Nat.two_pos (show m/2 ≤ m by omega))
    have hcount : gWith (largeMinimalBinaryKernelAtRank m n r) n ≤
        g q * (q*2^(r*(q.factorization 2+1).choose 2)) := by
      apply (Higman.gWith_le_of_order_cover (fun _ _ hG => hG.2.2)).trans
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [← he]
      simpa [gWith, g] using
        gWith_elementary_chief_factor_with_quotient_le (fun _ => True) 2 r q hr
    let B := m^3/16
    have hbits := action_bits_le hrz h.1 hq hqz
    have hnat : L*2^(2*m)*gWith (largeMinimalBinaryKernelAtRank m n r) n ≤ 2^(4*m)*g q*2^B := by
      have h' := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(2*m)) hL)
        (hcount.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hqm (Nat.pow_le_pow_right Nat.two_pos hbits))))
      calc
        _ ≤ (2^m*2^(2*m))*(g q*(2^m*2^B)) := h'
        _ = _ := by
          rw [show 4*m = m+2*m+m by omega, pow_add, pow_add]
          ring
    have hBr : (B:ℝ) ≤ (m:ℝ)^3/16 := by
      have hB : 16*B ≤ m^3 := by dsimp [B]; omega
      have hB' : (16:ℝ)*(B:ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast hB
      linarith
    have hreal : ((L*2^(2*m)*gWith (largeMinimalBinaryKernelAtRank m n r) n : ℕ) : ℝ) ≤
        (g (2^m) : ℝ) := by
      calc
        _ ≤ (2 : ℝ)^(4*m : ℕ)*(g q:ℝ)*2^B := by exact_mod_cast hnat
        _ ≤ (2 : ℝ)^(4*m : ℕ)*2^(4+(m:ℝ)^3/108)*2^((m:ℝ)^3/16) := by
          have hpowB : (2 : ℝ)^B ≤ (2 : ℝ)^((m:ℝ)^3/16) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hBr
          exact mul_le_mul (mul_le_mul_of_nonneg_left (quotient_count_le hm hq hqk hp hpower hC hM)
            (by positivity)) hpowB (by positivity) (by positivity)
        _ = (2 : ℝ)^(4*(m:ℝ)+4+(m:ℝ)^3/108+(m:ℝ)^3/16) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
        _ ≤ (2 : ℝ)^higmanExponent m :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (large_minimal_binary_kernel_gap hm)
        _ ≤ _ := higman_lower_bound (by omega)
    exact_mod_cast hreal
  · have hnone (G : FiniteGrp.{0}) : ¬largeMinimalBinaryKernelAtRank m n r G := fun hG => h ⟨hG.1,hG.2.1⟩
    simp [gWith,hnone]

/-- Counting by both the group order and the chief factor rank fits the strict
induction allowance, with no splitting hypothesis on the extension. -/
theorem mul_sum_largeMinimalBinaryKernel_le_of_later_power {M C m L : ℕ} (hm : 256 ≤ m)
    (hL : L ≤ 2^m) (hp : FinitePointwise m) (hpower : PowerUpperBound M C)
    (hC : C ≤ 16) (hM : M ≤ m/2+1) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LargeMinimalBinaryKernelClass m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let F (n : ℕ) := gWith (LargeMinimalBinaryKernelClass m n) n
  let A (n : ℕ) (i : Fin m) := largeMinimalBinaryKernelAtRank m n (i+1)
  have hcover (n : ℕ) : F n ≤ ∑ i, gWith (A n i) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G _ ⟨r,hr,hmr,q,he,hG⟩
    obtain ⟨hr₁,hrm⟩ := mem_Icc.mp hr
    let i : Fin m := ⟨r-1,by omega⟩
    have hi : (i:ℕ)+1 = r := by dsimp [i]; omega
    refine ⟨i,?_⟩
    dsimp [A,largeMinimalBinaryKernelAtRank]
    rw [hi]
    refine ⟨hmr,⟨q,he.symm⟩,?_⟩
    rwa [← he, Nat.mul_div_cancel_left q (Nat.two_pow_pos r)]
  have hI : I.card ≤ 2^m := by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _
  have hm' : m ≤ 2^m := (Nat.lt_two_pow_self (n := m)).le
  apply Nat.le_of_mul_le_mul_left (c := 2^(2*m)) _ (Nat.two_pow_pos _)
  calc
    _ = ∑ n ∈ I, L*2^(2*m)*F n := by rw [← mul_sum]; ring
    _ ≤ ∑ n ∈ I, ∑ i : Fin m, L*2^(2*m)*gWith (A n i) n := by
      apply sum_le_sum
      intro n _
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (hcover n)
    _ ≤ ∑ _ ∈ I, ∑ _ : Fin m, g (2^m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁,hnm⟩ := mem_Ico.mp hn
      exact sum_le_sum fun i _ => scaled_gWith_largeMinimalBinaryKernelAtRank_le hm hn₁ hnm
        (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt) hL hp hpower hC hM
    _ = I.card*m*g (2^m) := by simp [Nat.mul_assoc]
    _ ≤ _ := by
      rw [show 2*m = m+m by omega, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hI hm')

/-- The power bound beginning at 56 gives the estimate from exponent 256. -/
theorem mul_sum_largeMinimalBinaryKernel_le {m L : ℕ} (hm : 256 ≤ m) (hL : L ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LargeMinimalBinaryKernelClass m n) n) ≤ g (2^m) :=
  mul_sum_largeMinimalBinaryKernel_le_of_later_power hm hL hp hpower le_rfl (by omega)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_largeMinimalBinaryKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_largeMinimalBinaryKernel_le
