module

public import Erdos1160.NormalSolvableHall
public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.PrimeCubeAutRank
public import Erdos1160.PrimeCubeCountBudget
public import Erdos1160.PrimeCubeQuotientCover
public import Erdos1160.PrimeCubeCoreModel
public import Erdos1160.PrimeCubeSemidirectExtensionCount

import all Erdos1160.OddExtensionFibers

@[expose] public section

open Finset

namespace Erdos1160

local instance primeCubeResidualCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Groups outside the two normal Hall families at odd part (p^3). -/
def PrimeCubeResidual (p : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable (p ^ 3) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (p ^ 3) G

/-- At each binary core order, count the split quotients, then the extension
classes over each fixed quotient. -/
theorem gWith_prime_cube_residual_le (a p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    gWith (PrimeCubeResidual p) (2 ^ a * p ^ 3) ≤
      ∑ u ∈ primeCubeQuotientExponents a p, primeCubeKernelTerm (a - u) u p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let n := 2 ^ a * p ^ 3
  let U := primeCubeQuotientExponents a p
  have hp2 : p ≠ 2 := by omega
  let D (u : ℕ) := primeCubeQuotientCoverOfSylowBounds p u hp2
    (fun _ hA S => card_sylow_two_mulAut_prime_cube_le hp5 hA S)
    (fun _ hA S K => rank_subgroup_sylow_two_mulAut_prime_cube_le_four hp5 hA S K)
  let Q (u : ℕ) (i : (D u).Index) :=
    (D u).kernel i ⋊[(D u).action i] (D u).complement i
  let P (u : ℕ) (G : FiniteGrp.{0}) :=
    ∃ i : (D u).Index, ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
  have hsum : gWith (PrimeCubeResidual p) n ≤
      ∑ u : U, gWith (P u.val) n := by
    apply gWith_le_sum_of_cover
    rintro G hG ⟨_, hno⟩
    let B : Sylow 2 G := default
    have hB : ¬ B.toSubgroup.Normal := by
      intro hB
      let H : Sylow p G := default
      have hnd : ¬ p ∣ 2 ^ a := by
        intro h
        exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
      have hH := (sylow_card_index_of_card_eq_prime_pow_mul H (hG.trans (mul_comm _ _)) hnd).1
      exact hno ⟨⟨B, hB⟩, H.toSubgroup, hH, H.isPGroup'.isNilpotent⟩
    obtain ⟨u, hu1, hua, hcore, hQ, H, hHreg, hH, hcentral⟩ :=
      prime_cube_core_model B hp5 hG hB
    let : H.Normal := hHreg
    obtain ⟨i, ⟨e⟩⟩ := (D u).covers hQ H hH hcentral
    have huP := (D u).binary_le_of_nonempty ⟨i⟩
    refine ⟨⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, hua⟩, huP⟩⟩, i, ?_⟩
    change ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore e
  have hcount (u : U) : gWith (P u.val) n ≤ primeCubeKernelTerm (a - u.val) u.val p := by
    let r := a - u.val
    let W := g (2 ^ r) * 2 ^ primeCubeExtensionWeight r u.val
    let : Finite (D u.val).Index := (D u.val).finiteIndex
    let : Fintype (D u.val).Index := Fintype.ofFinite _
    have hua := (mem_Icc.mp (mem_filter.mp u.property).1).2
    have hn : 2 ^ r * (p ^ 3 * 2 ^ u.val) = n := by
      rw [mul_comm (p ^ 3), ← mul_assoc, ← pow_add]
      dsimp only [r, n]
      rw [Nat.sub_add_cancel hua]
    have hpoint (i : (D u.val).Index) :
        gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n ≤ W := by
      rw [← hn]
      have h := gWith_extensionOfKernelOrder_primeCubeSemidirect_le hp2 ((D u.val).action i)
        ((D u.val).card_kernel i) ((D u.val).card_complement i) ((D u.val).rank_complement i) r
      simpa only [W, Q, primeCubeExtensionWeight, add_comm, add_left_comm, add_assoc] using h
    calc
      _ ≤ ∑ i : (D u.val).Index, gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n :=
        gWith_le_sum_of_cover _ _ _ (fun _ _ h => h)
      _ ≤ ∑ _i : (D u.val).Index, W := sum_le_sum fun i _ => hpoint i
      _ = Nat.card (D u.val).Index * W := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
        rfl
      _ ≤ (p ^ 4 * (2 * p ^ 3) ^ 4) * W := Nat.mul_le_mul_right _ (D u.val).card_index_le
      _ = _ := by dsimp only [W, primeCubeKernelTerm, r]; ring
  calc
    _ ≤ ∑ u : U, gWith (P u.val) n := hsum
    _ ≤ ∑ u : U, primeCubeKernelTerm (a - u.val) u.val p := sum_le_sum fun u _ => hcount u
    _ = ∑ u ∈ U, primeCubeKernelTerm (a - u) u p := by
      exact U.sum_attach (fun j => primeCubeKernelTerm (a - j) j p)

/-- The prime-cube case reserves one factor (2^m) to sum over
the group orders smaller than (2^m). -/
theorem mul_prime_cube_residual_order_count_le {M C a p m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 2 ^ a * p ^ 3 < 2 ^ m) :
    L * 2 ^ m * gWith (PrimeCubeResidual p) (2 ^ a * p ^ 3) ≤ g (2 ^ m) :=
  mul_prime_cube_order_count_le hpower hm hM hbudget hp5 hn
    (gWith_prime_cube_residual_le a p hp hp5)

end Erdos1160

/-- info: 'Erdos1160.mul_prime_cube_residual_order_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_prime_cube_residual_order_count_le
