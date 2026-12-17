module

public import Erdos1160.FiniteTailJoin
public import Erdos1160.CumulativeEight
public import Erdos1160.CumulativeNine
public import Erdos1160.CumulativeTen
public import Erdos1160.StrictSevenFull
public import Erdos1160.SolvableNineFifteenTail
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The strict cumulative comparison with a later power cutoff -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mixedFixedSquarePrefixCount_le_cumulative (L : ℕ) :
    mixedFixedSquarePrefixCount L ≤ ∑ n ∈ Ico 1 (2^(L+2)), g n := by
  classical
  apply sum_le_sum_of_injOn (fun a => 3*2^a) (fun x _ y _ h =>
    (Nat.pow_right_injective (by decide : 2≤2)) (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) h)) ?_
    (fun a _ => Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite (3*2^a)))
    (fun _ _ _ => Nat.zero_le _)
  rintro _ h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have hpow := Nat.pow_le_pow_right Nat.two_pos (show a≤L by simpa using ha)
  rw [pow_add]
  exact mem_Ico.mpr ⟨by have := Nat.two_pow_pos a; omega,by have := Nat.two_pow_pos L; omega⟩

/-- The proved cumulative prefix pays for every small core in the odd-part-three sum. -/
theorem oddPartThreeBound_of_later_power_and_prefix {M C T : ℕ} (hpower : PowerUpperBound M C)
    (hseed : FiniteCumulative T) (hL : mixedFixedSquareTailCutoff M C+3≤T)
    (hbudget : 128*C≤2^(T-1)) (hlog : Nat.log 2 (128*C*C)+2≤T)
    (hthree : 32*C*C*3^(T-2)≤4^(T-2)) : OddPartThreeBound T := by
  let L := mixedFixedSquareTailCutoff M C
  have h257 : 257≤L := le_max_left _ _
  have hM : M≤L := (le_max_left M _).trans (le_max_right 257 _)
  change L+3≤T at hL
  have hpre := (mixedFixedSquarePrefixCount_le_cumulative L).trans
    ((hseed (L+2) (by omega) (by omega)).le.trans (g_pow_mono (show L+2≤T-1 by omega)))
  have hratio := two_pow_mul_g_le hpower (k:=T-1) (by omega) (by omega)
  rw [show T-1+1=T by omega] at hratio
  have hC : 0<C := by
    by_contra! h
    have he := hpower M (by omega)
    rw [show C=0 by omega,Nat.cast_zero,zero_mul] at he
    have hpos : 0<(g (2^M):ℝ) := by exact_mod_cast one_le_g (Nat.two_pow_pos M)
    linarith
  have hpaid : 128*mixedFixedSquarePrefixCount L≤g (2^T) := by
    apply Nat.le_of_mul_le_mul_left (c:=C) _ hC
    calc
      _ ≤ (128*C)*g (2^(T-1)) := by rw [←Nat.mul_assoc,Nat.mul_comm C 128]; gcongr
      _ ≤ _ := (Nat.mul_le_mul_right _ hbudget).trans hratio
  apply oddPartThreeBound_of_mixed_count hpower (by omega) (by omega) hlog hthree
  intro m hm
  have h := mixed_odd_three_bound_of_powerUpperBound_of_prefix hpower (hpaid.trans (g_pow_mono hm))
  exact (Nat.mul_le_mul_right _ (by decide : 32≤64)).trans h

/-- A later power estimate and a cumulative prefix leave only the weighted large odd-part
remainder. At each exponent the estimate of that remainder may use the preceding rows. -/
theorem finiteCumulative_of_later_power_and_narrowed_remainder {M C T : ℕ} (hpower : PowerUpperBound M C)
    (hseed : FiniteCumulative T) (hL : mixedFixedSquareTailCutoff M C+3≤T)
    (hM : 56*M≤55*T) (hrate : 64*C*T<2^(T-1))
    (hsmall : smallPrimeTailCutoff M C≤T) (hsol : solvableNineFifteenKernelWeightCutoff M C 25≤T)
    (hns : max (M+6) (max 132 (C+7))≤T) (hthree : 32*C*C*3^(T-2)≤4^(T-2))
    (hrest : ∀ m, T≤m → FiniteCumulative m → NarrowedLargeOddPartRemainderAt m) (N : ℕ) :
    FiniteCumulative N := by
  have h257 : 257≤mixedFixedSquareTailCutoff M C := le_max_left _ _
  have hMT : M≤T := by omega
  have hbound : 128*C≤2^(T-1) := (show 128*C≤64*C*T by
    nlinarith only [Nat.mul_le_mul_left (64*C) (show 2≤T by omega)]).trans hrate.le
  have hlog : Nat.log 2 (128*C*C)+2≤T := by
    unfold smallPrimeTailCutoff at hsmall
    omega
  have hodd := oddPartThreeBound_of_later_power_and_prefix hpower hseed hL hbound hlog hthree
  have hpow : PowerUpperBound T C := fun n hn => hpower n (hMT.trans hn)
  have hdy (k : ℕ) (hk : T≤k+1) : 8*C*(k+1)<2^k := by
    have h := dyadic_power_rate_mono (by omega : 1≤T) hk hrate
    rw [Nat.add_sub_cancel] at h
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (by decide : 8≤64))).trans_lt h
  induction N with
  | zero => intro m _ hm; omega
  | succ m ih =>
    intro k hk hkm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkm) with hlt | heq
    · exact ih k hk hlt
    subst k
    by_cases hbefore : m<T
    · exact hseed m hk hbefore
    have hm : T≤m := by omega
    have hdyadic := (Nat.mul_le_mul_left 8 (sum_oddPart_one_le g m)).trans_lt
      (eight_mul_sum_powers_lt hpow hdy (by omega) hm)
    have hthree' := hodd m hm
    have hprime := smallPrimeOddPartBound_of_powerUpperBound hpower m (hsmall.trans hm)
    have hsolv := solvableNineFifteenBound_of_powerUpperBound hpower m (hsol.trans hm)
    have hnsol := nonsolvableNineFifteenBound_of_powerUpperBound hpower m (hns.trans hm)
    have hbudget : 64*C≤2^m := (show 64*C≤128*C by omega).trans
      (hbound.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    have hlarge := large_odd_part_bound_at_of_narrowed_remainder hpower (by omega : 256≤m)
      (by omega) hbudget (hrest m hm ih)
    have hsum := sum_oddPart_ne_one_le m
    have hsplit : ∑ n ∈ Ico 1 (2^m), g n = ∑ n ∈ Ico 1 (2^m) with oddPart n=1, g n +
        ∑ n ∈ Ico 1 (2^m) with oddPart n≠1, g n := (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    omega

/-- For coefficients up to sixteen, the finite prefix and two explicit cutoff
inequalities suffice for the strict comparison from seven. -/
theorem sum_from_seven_of_later_power_and_narrowed_remainder {M C T : ℕ} (hpower : PowerUpperBound M C)
    (hC : C≤16) (hT : max 257 M+7≤T) (hM : 56*M≤55*T) (hseed : FiniteCumulative T)
    (hrest : ∀ m, T≤m → FiniteCumulative m → NarrowedLargeOddPartRemainderAt m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) := by
  have hc4 : Nat.clog 2 C ≤ 4 := Nat.clog_le_of_le_pow hC
  have hc11 : Nat.clog 2 (128*C) ≤ 11 := Nat.clog_le_of_le_pow
    ((Nat.mul_le_mul_left 128 hC).trans (by decide))
  have hc12 : Nat.clog 2 (2*128*C) ≤ 12 := Nat.clog_le_of_le_pow
    ((Nat.mul_le_mul_left (2*128) hC).trans (by decide))
  have hl15 : Nat.log 2 (128*C*C)≤15 := (Nat.log_mono_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left 128 hC) hC)).trans (by decide)
  have hl19 : Nat.log 2 (128*C^3)≤19 :=
    (Nat.log_mono_right (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hC 3))).trans (by decide)
  have hL : mixedFixedSquareTailCutoff M C+3≤T := by unfold mixedFixedSquareTailCutoff; omega
  have hsmall : smallPrimeTailCutoff M C≤T := by
    simp only [smallPrimeTailCutoff,smallPrimeBothNonnormalKernelWeightCutoff,oddPartPrimeKernelWeightCutoff,
      max_le_iff]
    omega
  have hsol : solvableNineFifteenKernelWeightCutoff M C 25≤T := by
    unfold solvableNineFifteenKernelWeightCutoff
    omega
  have hrate : 64*C*T<2^(T-1) :=
    (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 64 hC)).trans_lt
      (dyadic_power_rate_mono (K:=56) (by decide) (by omega) (by decide))
  have hthree : 32*C*C*3^(T-2)≤4^(T-2) := three_pow_budget_mono (k₀:=32) (by omega)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 32 hC) hC)).trans (by decide))
  intro m hm
  by_cases hearly : m≤10
  · have h : m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact cumulative_seven_proved
    · exact cumulative_eight_proved
    · exact cumulative_nine_lt_proved
    · exact cumulative_ten_lt_proved
  · exact finiteCumulative_of_later_power_and_narrowed_remainder hpower hseed hL hM hrate hsmall hsol
      (by omega) hthree hrest (m+1) m (by omega) (Nat.lt_succ_self m)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_of_later_power_and_narrowed_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_of_later_power_and_narrowed_remainder

/-- info: 'Erdos1160.sum_from_seven_of_later_power_and_narrowed_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_later_power_and_narrowed_remainder
