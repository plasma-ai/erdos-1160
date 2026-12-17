module

public import Erdos1160.Hypotheses

/-! # Summing extension counts over the actual quotient orders -/

public section

open Finset

namespace Erdos1160

/-- For a fixed kernel order, each ambient order has a distinct quotient
order. A cumulative comparison at the quotient cutoff therefore bounds the
entire sum of extension counts. -/
theorem sum_le_mul_g_of_fixed_kernel_quotient_orders {m z d B : ℕ}
    (hz : 11 ≤ z) (hzm : z < m) (hprod : 2^m ≤ d*2^z) (hp : FiniteCumulative m)
    (F : ℕ → ℕ) (hzero : ∀ n, ¬ d ∣ n → F n = 0)
    (hcount : ∀ v, 0 < v → v < 2^z → F (d*v) ≤ B*g v) :
    (∑ n ∈ Ico 1 (2^m), F n) ≤ B*g (2^z) := by
  let I := Ico 1 (2^m)
  let J := I.filter (fun n => d ∣ n)
  let K := Ico 1 (2^z)
  have heq : (∑ n ∈ I, F n) = ∑ n ∈ J, F n := by
    change _ = ∑ n ∈ I.filter (fun n => d ∣ n), F n
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hd : d ∣ n
    · simp [hd]
    · simp [hd,hzero n hd]
  have hfactor (n : ℕ) (hn : n ∈ J) : d*(n/d) = n :=
    Nat.mul_div_cancel' (mem_filter.mp hn).2
  have hmap (n : ℕ) (hn : n ∈ J) : n/d ∈ K := by
    obtain ⟨hn₁,hnm⟩ := mem_Ico.mp (mem_filter.mp hn).1
    refine mem_Ico.mpr ⟨?_,?_⟩
    · by_contra! hq
      have he := hfactor n hn
      have hq0 : n/d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hq)
      rw [hq0, mul_zero] at he
      omega
    · apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [hfactor n hn]
      exact hnm.trans_le hprod
  have hsum : (∑ n ∈ J, F n) ≤ ∑ v ∈ K, B*g v := by
    apply sum_le_sum_of_injOn (fun n => n/d)
    · intro a ha b hb h
      change a/d = b/d at h
      rw [← hfactor a ha,← hfactor b hb,h]
    · rintro _ hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      exact hmap n hn
    · intro n hn
      obtain ⟨hv,hvz⟩ := mem_Ico.mp (hmap n hn)
      simpa only [hfactor n hn] using hcount (n/d) hv hvz
    · exact fun _ _ _ => Nat.zero_le _
  rw [heq]
  exact hsum.trans ((mul_sum ..).symm.le.trans
    (Nat.mul_le_mul_left B (hp z hz hzm).le))

end Erdos1160

/-- info: 'Erdos1160.sum_le_mul_g_of_fixed_kernel_quotient_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_le_mul_g_of_fixed_kernel_quotient_orders
