module

public import Erdos1160.NormalSolvableHall
public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.PrimeFourthCoreModel
public import Erdos1160.PrimeFourthCountBudget
public import Erdos1160.PrimeFourthQuotientCover
public import Erdos1160.PrimePowerSemidirectExtensionCount

import all Erdos1160.OddExtensionFibers
import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Erdos1160

local instance primeFourthNormalHallResidualCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The classes outside the two normal families whose Sylow two-core quotient
has a normal odd Sylow subgroup. -/
def PrimeFourthNormalHallResidual (p : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable (p ^ 4) G ∧ ¬ HasNormalSylowTwoWithNilpotentComplement (p ^ 4) G ∧
    ∃ P : Sylow 2 G, ∃ S : Sylow p (G ⧸ P.normalCore), S.toSubgroup.Normal

/-- At each binary core order, count the split quotients and then the
extension classes over each fixed quotient. -/
theorem gWith_prime_fourth_normal_hall_residual_le (a p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    gWith (PrimeFourthNormalHallResidual p) (2 ^ a * p ^ 4) ≤
      ∑ u ∈ primeFourthQuotientExponents a p, primeFourthKernelTerm (a - u) u p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let n := 2 ^ a * p ^ 4
  let U := primeFourthQuotientExponents a p
  have hp2 : p ≠ 2 := by omega
  let D (u : ℕ) := primeFourthQuotientCover p u hp5
  let Q (u : ℕ) (i : (D u).Index) :=
    (D u).kernel i ⋊[(D u).action i] (D u).complement i
  let P (u : ℕ) (G : FiniteGrp.{0}) :=
    ∃ i : (D u).Index, ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
  have hsize : 8 * (p - 1) ^ 4 ≤ 8 * p ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p 1) 4)
  have hsum : gWith (PrimeFourthNormalHallResidual p) n ≤ ∑ u : U, gWith (P u.val) n := by
    apply gWith_le_sum_of_cover
    rintro G hG ⟨_, hno, B, S, hS⟩
    have hB : ¬ B.toSubgroup.Normal := by
      intro hB
      let H : Sylow p G := default
      have hnd : ¬ p ∣ 2 ^ a := by
        intro h
        exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
      have hH := (sylow_card_index_of_card_eq_prime_pow_mul H (hG.trans (mul_comm _ _)) hnd).1
      exact hno ⟨⟨B, hB⟩, H.toSubgroup, hH, H.isPGroup'.isNilpotent⟩
    obtain ⟨u, hu1, hua, hcore, hQ, hSCard, hcentral⟩ :=
      prime_fourth_normal_core_model B hp2 hG hB S hS
    let : S.toSubgroup.Normal := hS
    obtain ⟨i, ⟨e⟩⟩ := (D u).covers hQ S.toSubgroup hSCard hcentral
    have huP : 2 ^ u ≤ 8 * p ^ 4 := ((D u).binary_le_of_nonempty ⟨i⟩).trans hsize
    refine ⟨⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, hua⟩, huP⟩⟩, i, ?_⟩
    change ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore e
  have hcount (u : U) : gWith (P u.val) n ≤ primeFourthKernelTerm (a - u.val) u.val p := by
    let r := a - u.val
    let W := g (2 ^ r) * 2 ^ primeFourthExtensionWeight r u.val
    let : Finite (D u.val).Index := (D u.val).finiteIndex
    let : Fintype (D u.val).Index := Fintype.ofFinite _
    have hua := (mem_Icc.mp (mem_filter.mp u.property).1).2
    have hn : 2 ^ r * (p ^ 4 * 2 ^ u.val) = n := by
      rw [mul_comm (p ^ 4), ← mul_assoc, ← pow_add]
      dsimp only [r, n]
      rw [Nat.sub_add_cancel hua]
    have hpoint (i : (D u.val).Index) :
        gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n ≤ W := by
      rw [← hn]
      have h := gWith_extensionOfKernelOrder_primePowerSemidirect_le hp2 ((D u.val).action i)
        ((D u.val).card_kernel i) ((D u.val).card_complement i) ((D u.val).rank_complement i) r
      simpa only [W, Q, primeFourthExtensionWeight, show 2 * r * 4 = 8 * r by omega,
        add_comm, add_left_comm, add_assoc] using h
    have hcard : Nat.card (D u.val).Index ≤ p ^ 10 * (8 * p ^ 4) ^ 6 :=
      (card_primeFourthQuotientCover_index_le p u.val hp5).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 6))
    calc
      _ ≤ ∑ i : (D u.val).Index, gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n :=
        gWith_le_sum_of_cover _ _ _ (fun _ _ h => h)
      _ ≤ ∑ _i : (D u.val).Index, W := sum_le_sum fun i _ => hpoint i
      _ = Nat.card (D u.val).Index * W := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
        rfl
      _ ≤ (p ^ 10 * (8 * p ^ 4) ^ 6) * W := Nat.mul_le_mul_right _ hcard
      _ = _ := by dsimp only [W, primeFourthKernelTerm, r]; ring
  calc
    _ ≤ ∑ u : U, gWith (P u.val) n := hsum
    _ ≤ ∑ u : U, primeFourthKernelTerm (a - u.val) u.val p := sum_le_sum fun u _ => hcount u
    _ = ∑ u ∈ U, primeFourthKernelTerm (a - u) u p := by
      exact U.sum_attach (fun j => primeFourthKernelTerm (a - j) j p)

end Erdos1160

/-- info: 'Erdos1160.gWith_prime_fourth_normal_hall_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_prime_fourth_normal_hall_residual_le
