module

public import Erdos1160.LaterPowerBoundedKernelJoin
import all Erdos1160.LaterPowerCountedRemainder
public import Erdos1160.SolvableLargeOddPartStrictTail
import all Erdos1160.LargeOddPartAfterPrimeSquares
import Erdos1160.OddPartTwentySevenCountBudget
import Erdos1160.OddPartTwentySevenResidualCount
import Erdos1160.OddTwentyOneSolvableTail

/-! # The solvable classes in the later-power large odd-part remainder -/

@[expose] public section

open Finset

namespace Erdos1160

/-- On light rows the factor reserved for the order in the chief-factor envelope
can instead pay the multiplier on the solvable count. -/
private theorem scaled_light_solvable_le {m n L : ℕ} (hm : 256 ≤ m) (hn : 0 < n)
    (hnm : n < 2^m) (ha : 7*n.factorization 2 ≤ 5*m) (hL : L ≤ 64*2^m) :
    L*2^m*gWith (fun G => Group.IsSolvable G) n ≤ g (2^m) := by
  have hlt : 2^n.factorization 2*oddPart n < 2^m := by rwa [two_pow_mul_oddPart]
  have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow (odd_oddPart hn.ne') hlt
  rw [two_pow_mul_oddPart] at hlog
  have hpos : (0:ℝ) < chiefFactorEnvelope n := by exact_mod_cast chiefFactorEnvelope_pos hn
  have he := (chiefFactorEnvelope_mul_pow_le_higman_of_log_bound_wide hm ha hpos
    (by convert hlog using 1; ring)).trans (higman_lower_bound (by omega))
  calc
    _ ≤ (64*2^m)*2^m*chiefFactorEnvelope n :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hL) (gWith_solvable_le_chiefFactorEnvelope n hn)
    _ = 2^(2*m+6)*chiefFactorEnvelope n := by rw [two_mul m,pow_add,pow_add]; ring
    _ ≤ _ := by exact_mod_cast he

private theorem scaled_heavy_solvable_le {M C m n L : ℕ} (hpower : PowerUpperBound M C)
    (hm : 256 ≤ m) (hM : M ≤ 5*m/7+2) (hLC : L*C ≤ 2^m)
    (hn : 0 < n) (hnm : n < 2^m) (ha : 5*m < 7*n.factorization 2)
    (ht : n.factorization 2+6 ≤ m) :
    L*2^m*gWith (fun G => Group.IsSolvable G) n ≤ g (2^m) := by
  let a := n.factorization 2
  let t := m-a
  have hat : a+t=m := by dsimp [a,t]; omega
  have he : 2^a*oddPart n=n := two_pow_mul_oddPart n
  have hqt : oddPart n ≤ 2^t := (Nat.lt_of_mul_lt_mul_left
    (show 2^a*oddPart n < 2^a*2^t by rw [he,←pow_add,hat]; exact hnm)).le
  have ha' : 5*m < 7*a := ha
  have ht' : a+6 ≤ m := ht
  have hv := mul_solvable_core_binary_heavy_order_count_le_of_five_mul_le hpower
    (by omega : M ≤ a+1) (by omega) (by omega : 6 ≤ t) (by omega) (odd_oddPart hn.ne')
    hqt (hat.symm ▸ hLC)
  simpa only [hat,he] using hv

private theorem sum_weighted_rows {m L : ℕ} (F : ℕ → ℕ) (I : Finset ℕ)
    (hI : I.card ≤ 2^m) (hrow : ∀ n ∈ I, L*2^m*F n ≤ g (2^m)) :
    L*(∑ n ∈ I,F n) ≤ g (2^m) := by
  apply Nat.le_of_mul_le_mul_left (c := 2^m) _ (Nat.two_pow_pos _)
  calc
    _ = ∑ n ∈ I,L*2^m*F n := by rw [←mul_sum]; ring
    _ ≤ ∑ _ ∈ I,g (2^m) := sum_le_sum hrow
    _ = I.card*g (2^m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- All solvable classes with odd part at least thirty-three satisfy the
variable weighted bound with a later-starting power estimate. -/
theorem mul_sum_large_odd_part_solvable_le_of_later_power {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : M ≤ 5*m/7+2)
    (hL : L ≤ 64*2^m) (hLC : L*C ≤ 2^m) :
    L*(∑ n ∈ Ico 1 (2^m) with 33 ≤ oddPart n,gWith (fun G => Group.IsSolvable G) n) ≤ g (2^m) := by
  classical
  apply sum_weighted_rows
  · exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  intro n hn
  obtain ⟨hI,hq⟩ := mem_filter.mp hn
  obtain ⟨hnpos,hnm⟩ := mem_Ico.mp hI
  by_cases ha : 7*n.factorization 2 ≤ 5*m
  · exact scaled_light_solvable_le hm hnpos hnm ha hL
  have ht : 2^(n.factorization 2+5) < 2^m := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (by omega : 2^5 ≤ oddPart n)).trans_lt
      (show 2^n.factorization 2*oddPart n < 2^m by rwa [two_pow_mul_oddPart])
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
  exact scaled_heavy_solvable_le hpower hm hM hLC hnpos hnm (by omega) (by omega)

/-- The two normal-subgroup exclusions already present in the narrowed remainder
leave this solvable family at odd parts at least seventeen. -/
def LaterPowerSolvableResidual (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  17 ≤ oddPart n ∧ Group.IsSolvable G ∧ ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G


/-- Every solvable class surviving the two Hall exclusions is counted, including
the odd parts from seventeen through thirty-one on the last binary row. -/
theorem mul_sum_laterPowerSolvableResidual_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10*M ≤ 7*m)
    (hL : L ≤ 64*2^m) (hLC : 3*L*C ≤ 2^m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerSolvableResidual n) n) ≤ g (2^m) := by
  classical
  apply sum_weighted_rows
  · rw [Nat.card_Ico]; exact Nat.sub_le _ _
  intro n hn
  obtain ⟨hnpos,hnm⟩ := mem_Ico.mp hn
  by_cases hsmall : ¬ 17 ≤ oddPart n
  · have hempty (G : FiniteGrp.{0}) : ¬ LaterPowerSolvableResidual n G := fun h => hsmall h.1
    simp [gWith,hempty]
  have h17 : 17 ≤ oddPart n := not_not.mp hsmall
  let F := LaterPowerSolvableResidual n
  have hsol : gWith F n ≤ gWith (fun G => Group.IsSolvable G) n :=
    Higman.gWith_le_of_order_cover (fun _ _ h => h.2.1)
  have hLC' : L*C ≤ 2^m := (Nat.mul_le_mul_right _ (by omega : L ≤ 3*L)).trans hLC
  by_cases ha : 7*n.factorization 2 ≤ 5*m
  · exact (Nat.mul_le_mul_left _ hsol).trans (scaled_light_solvable_le hm hnpos hnm ha hL)
  by_cases ht : n.factorization 2+6 ≤ m
  · exact (Nat.mul_le_mul_left _ hsol).trans
      (scaled_heavy_solvable_le hpower hm (by omega) hLC' hnpos hnm (by omega) ht)
  let a := n.factorization 2
  let q := oddPart n
  have he : 2^a*q=n := two_pow_mul_oddPart n
  have hsmall : q < 33 := by
    by_contra! hq
    have hx : 2^(a+5) < 2^m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ (by omega : 2^5 ≤ q)).trans_lt (show 2^a*q < 2^m by rw [he]; exact hnm)
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hx
    dsimp [a] at h
    omega
  have enum : ∀ x : Fin 33, 17 ≤ x.val → Odd x.val →
      x.val.Prime ∨ x.val=21 ∨ x.val=25 ∨ x.val=27 := by decide +kernel
  rcases enum ⟨q,hsmall⟩ h17 (odd_oddPart (by omega : n ≠ 0)) with hprime | h21 | h25 | h27
  · have heven : 2 ∣ n := by
      have hapos : 0 < a := by dsimp [a]; omega
      exact he ▸ (dvd_pow_self 2 hapos.ne').trans (dvd_mul_right (2^a) q)
    have hc := mul_even_prime_residual_order_count_le hpower hm (by omega) hLC' hnpos hnm h17
      ⟨hprime,heven⟩
    exact (Nat.mul_le_mul_left _ (Higman.gWith_le_of_order_cover
      (P := F) (fun _ _ h => h.2.2))).trans hc
  · have horder : 2^a*21=n := h21 ▸ he
    have hc := mul_odd_twenty_one_solvable_order_le (L := 3*L) hpower hm hM hLC (horder.symm ▸ hnm)
    rw [horder] at hc
    apply (Nat.mul_le_mul_left _ hsol).trans
    exact Nat.le_of_mul_le_mul_left (c := 3) (by simpa only [Nat.mul_assoc] using hc) (by decide)
  · have hq : oddPart n=5^2 := h25
    have horder : 2^a*5^2=n := hq ▸ he
    have hc := mul_prime_square_order_count_le_from_256 hpower hm hM hLC' (by decide : 5≤5)
      (horder.symm ▸ hnm) (gWith_solvable_prime_square_residual_le a 5 (by decide) (by decide))
    rw [horder] at hc
    apply (Nat.mul_le_mul_left _ (Higman.gWith_le_of_order_cover (P := F)
      (Q := SolvablePrimeSquareResidual 5) ?_)).trans hc
    intro G _ h
    exact ⟨h.2.1,hq ▸ h.2.2⟩
  · have hq : oddPart n=27 := h27
    have horder : 2^a*27=n := hq ▸ he
    have hc := mul_odd_part_twenty_seven_order_le hpower hm hM hLC' (horder.symm ▸ hnm)
      (gWith_odd_part_twenty_seven_residual_le a)
    rw [horder] at hc
    apply (Nat.mul_le_mul_left _ (Higman.gWith_le_of_order_cover (P := F)
      (Q := OddPartTwentySevenResidual) ?_)).trans hc
    intro G _ h
    change ¬ HasNormalSolvable 27 G ∧ ¬ HasNormalSylowTwoWithNilpotentComplement 27 G
    exact hq ▸ h.2.2

/-- The bounded binary kernels and the solvable part of the narrowed remainder. -/
def LaterPowerBoundedKernelOrSolvableFamily (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  LaterPowerBoundedKernelFamily m n G ∨ LaterPowerSolvableResidual n G

/-- The union retains the one-in-1024 allowance of the bounded binary kernels. -/
theorem mul_sum_laterPowerBoundedKernelOrSolvableFamily_le_of_40430_le {M C m L : ℕ}
    (hm : 40430 ≤ m) (hL : 256*(80*L) ≤ 2^m) (hL' : 6912*L ≤ 2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : 2*M ≤ m) :
    L*(∑ n ∈ Ico 1 (2^m),gWith (LaterPowerBoundedKernelOrSolvableFamily m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let A := LaterPowerBoundedKernelFamily m
  let B := LaterPowerSolvableResidual
  have ha := mul_sum_laterPowerBoundedKernelFamily_le_of_40430_le (L := 2*L) hm (by omega) (by omega) hp hpower hC hM
  have hb := mul_sum_laterPowerSolvableResidual_le (m := m) (L := 2*L) hpower (by omega) (by omega)
    (by omega) ((Nat.mul_le_mul_left _ hC).trans (by omega))
  have hrow (n : ℕ) : gWith (LaterPowerBoundedKernelOrSolvableFamily m n) n ≤ gWith (A n) n+gWith (B n) n := by
    let P : Fin 2 → FiniteGrp.{0} → Prop := ![A n,B n]
    have hc := Higman.gWith_le_sum_of_order_cover (P := LaterPowerBoundedKernelOrSolvableFamily m n)
      P (n := n) (by rintro _ _ (h | h); exact ⟨0,h⟩; exact ⟨1,h⟩)
    simpa [P,Fin.sum_univ_two] using hc
  have hs := sum_le_sum (s := I) (fun n _ => hrow n)
  rw [sum_add_distrib] at hs
  apply (Nat.mul_le_mul_left L hs).trans
  change 2*L*(∑ n ∈ I,gWith (A n) n) ≤ _ at ha
  change 2*L*(∑ n ∈ I,gWith (B n) n) ≤ _ at hb
  rw [Nat.mul_assoc] at ha hb
  rw [Nat.mul_add]
  omega

theorem mul_sum_laterPowerBoundedKernelOrSolvableFamily_le {M C m L : ℕ}
    (hm : 60054 ≤ m) (hL : 256*(80*L) ≤ 2^m) (hL' : 6912*L ≤ 2^(m/2))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : 2*M ≤ m) :
    L*(∑ n ∈ Ico 1 (2^m),gWith (LaterPowerBoundedKernelOrSolvableFamily m n) n) ≤ g (2^m) :=
  mul_sum_laterPowerBoundedKernelOrSolvableFamily_le_of_40430_le (by omega) hL hL' hp hpower hC hM

/-- The later-power strict induction with the solvable part already charged. -/
theorem sum_from_seven_of_later_power_and_nonsolvable_bounded_kernel_remainder_of_40430_le {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C≤16) (hT : 40430≤T) (hM : 2*M≤T)
    (hseed : FiniteCumulative T)
    (hout : ∀ m, T≤m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (fun n G => LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) := by
  refine sum_from_seven_of_later_power_and_counted_remainders_of_prefix hpower hC
    (by omega) (by omega) hseed LaterPowerBoundedKernelOrSolvableFamily ?_ ?_
  · intro m hm hp
    exact mul_sum_laterPowerBoundedKernelOrSolvableFamily_le_of_40430_le (by omega)
      ((by decide : 256*(80*1024)≤2^25).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      ((by decide : 6912*1024≤2^23).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      hp hpower hC (by omega)
  · intro m hm hp
    classical
    apply le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) (hout m hm hp)
    intro n hn
    have h17 := (mem_filter.mp hn).2.1
    apply Higman.gWith_le_of_order_cover
    rintro G _ ⟨hR,hF⟩
    refine ⟨hR,?_⟩
    rintro (h | h)
    · exact hF (Or.inl h)
    · exact hF (Or.inr ⟨h17,h,hR.1,hR.2.1⟩)

theorem sum_from_seven_of_later_power_and_nonsolvable_bounded_kernel_remainder {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C≤16) (hT : 60054≤T) (hM : 2*M≤T)
    (hseed : FiniteCumulative T)
    (hout : ∀ m, T≤m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (fun n G => LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_nonsolvable_bounded_kernel_remainder_of_40430_le hpower hC (by omega) hM hseed hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_later_power_and_nonsolvable_bounded_kernel_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_later_power_and_nonsolvable_bounded_kernel_remainder
