module

public import Erdos1160.InductiveShortTerminalJoin
public import Erdos1160.InductiveSmallCenterKernelSum
public import Erdos1160.RankSylowKernelSum
public import Erdos1160.LargeMinimalBinaryKernel
public import Erdos1160.NonFrattiniBinaryKernelWindow
public import Erdos1160.TerminalAbelianIndex
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Combining the inductive terminal and binary kernel counts -/

public section

open Finset

namespace Erdos1160

/-- The five families counted from the lower-exponent pointwise comparisons. -/
def InductiveBinaryKernelFamily (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  InductiveShortTerminalEdgeClass m n G ∨ LargeMinimalBinaryKernelClass m n G ∨
    HasComplementedBinaryKernelInWindow m G ∨ HasSmallCenterBinaryKernelInWindow m G ∨
      HasLowRankSylowKernelInWindow m G

/-- The five families together use the same one-in-1024 allowance as the short terminals. -/
theorem mul_sum_inductiveBinaryKernelFamily_le {m L : ℕ} (hm : 256 ≤ m) (hL : 256*(3*L) ≤ 2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (InductiveBinaryKernelFamily m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let F := InductiveShortTerminalEdgeClass m
  let K := LargeMinimalBinaryKernelClass m
  let C := HasComplementedBinaryKernelInWindow m
  let Z := HasSmallCenterBinaryKernelInWindow m
  let R := HasLowRankSylowKernelInWindow m
  have hrow (n : ℕ) : gWith (InductiveBinaryKernelFamily m n) n ≤
      gWith (F n) n + (gWith (K n) n + (gWith C n + (gWith Z n + gWith R n))) := by
    let A : Fin 5 → FiniteGrp.{0} → Prop := ![F n,K n,C,Z,R]
    have h := Higman.gWith_le_sum_of_order_cover A (n := n) (P := InductiveBinaryKernelFamily m n) (by
      rintro _ _ (h | h | h | h | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩)
    simpa [A,Fin.sum_univ_succ,Nat.add_assoc] using h
  have hF := mul_sum_inductiveShortTerminal_le (L := 12*L) (by omega : 7 ≤ m) (by omega) hp hpower
  have hK := mul_sum_largeMinimalBinaryKernel_le (L := 12*L) hm (by omega) hp hpower
  have hC := mul_sum_complementedBinaryKernelWindow_le hL hp hpower
  have hZ := mul_sum_smallCenterBinaryKernelWindow_le hL hp hpower
  have hcard : 2*(m+1) ≤ 2^m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [hk]
    clear hk
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 3+(k+1) = (3+k)+1 by omega, pow_succ]
      omega
  have hR := mul_sum_lowRankSylowKernelWindow_le_of_multiplicity hL hcard hp hpower
  have hfour {x : ℕ} (hx : (3*L)*x ≤ g (2^m)) : (12*L)*x ≤ 4*g (2^m) := by
    calc
      _ = 4*((3*L)*x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  have htwo : (12*L)*(∑ n ∈ I, gWith R n) ≤ 2*g (2^m) := by
    calc
      _ = 2*((2*(3*L))*(∑ n ∈ I, gWith R n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hR
  have hsum := Nat.mul_le_mul_left (12*L) (sum_le_sum (s := I) (fun n _ => hrow n))
  simp only [sum_add_distrib,Nat.mul_add] at hsum
  apply Nat.le_of_mul_le_mul_left (c := 12) _ (by decide)
  rw [← Nat.mul_assoc]
  exact hsum.trans ((Nat.add_le_add hF (Nat.add_le_add hK
    (Nat.add_le_add (hfour hC) (Nat.add_le_add (hfour hZ) htwo)))).trans_eq (by omega))

/-- Within the short-terminal gap and binary windows, every surviving terminal
has large index for each of its abelian 2-subgroups. -/
theorem lt_abelian_index_exponent_of_outside_inductiveBinaryKernelFamily {m n u q e : ℕ}
    {G : FiniteGrp.{0}} (P : Sylow 2 G) (hG : Nat.card G = n) (hnm : n < 2^m)
    (ht : 216 ≤ m-(n.factorization 2+1)) (ha : 16*(m-(n.factorization 2+1)+1) ≤ n.factorization 2)
    (hout : ¬ InductiveBinaryKernelFamily m n G)
    (hD : Nat.card (G ⧸ P.normalCore) = 2^u*q) (hq : Odd q)
    (hqt : q ≤ 2^(m-(n.factorization 2+1)+1))
    (A : Subgroup (G ⧸ P.normalCore)) [IsMulCommutative A]
    (hA : Nat.card A * 2^e = 2^u) :
    3*(m-(n.factorization 2+1)+1) < e := by
  have hfac : (Nat.card (G ⧸ P.normalCore)).factorization 2 = u := by
    rw [hD,Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hq.pos.ne',
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,add_zero]
  have hu : 8*(m-(n.factorization 2+1)+1) < u := by
    by_contra! hu
    exact hout (Or.inl (inductiveShortTerminalEdgeClass_of_binary_exponent P hG hnm ht ha (hfac.symm ▸ hu)))
  exact lt_abelian_index_exponent_sylowCore_quotient P hD hq hqt hu A hA

/-- The strict induction leaves only the complement of the five families on the high rows. -/
theorem finiteCumulative_of_inductiveBinaryKernel_remainders {T : ℕ} (hT : 256 ≤ T)
    (hseed : FiniteCumulative T) (hpower : PowerUpperBound 56 16)
    (hrest : ∀ m, T ≤ m → FiniteCumulative m →
      StrictHighBinaryHeavyAfterFamilyAt (InductiveBinaryKernelFamily m) m ∧
        StrictLargeOddPartAfterProjectiveOrProductSocleAt m) (M : ℕ) :
    FiniteCumulative M :=
  finiteCumulative_of_counted_high_family_remainders hT hseed hpower InductiveBinaryKernelFamily
    (fun _ hm hp => mul_sum_inductiveBinaryKernelFamily_le hm
      ((by decide : 256*(3*1024) ≤ 2^20).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))) hp hpower) hrest M

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_of_inductiveBinaryKernel_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_of_inductiveBinaryKernel_remainders

/-- info: 'Erdos1160.lt_abelian_index_exponent_of_outside_inductiveBinaryKernelFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lt_abelian_index_exponent_of_outside_inductiveBinaryKernelFamily
