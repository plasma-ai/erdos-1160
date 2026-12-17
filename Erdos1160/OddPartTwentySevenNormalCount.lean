module

public import Erdos1160.NormalSolvableHall
public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.OddPartTwentySevenCore
public import Erdos1160.OddPartTwentySevenCountBudget
public import Erdos1160.PrimeCubeQuotientCoverRank
public import Erdos1160.PrimeCubeSemidirectExtensionCount

import all Erdos1160.OddExtensionFibers

@[expose] public section

open Finset

namespace Erdos1160

local instance oddPartTwentySevenNormalCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddPartTwentySevenNormalCountPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The quotient by the Sylow two-core has a normal Sylow three subgroup. -/
def HasNormalSylowThreeInBinaryCoreQuotient (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : Sylow 2 G) (S : Sylow 3 (G ⧸ P.normalCore)), S.toSubgroup.Normal

/-- The normal Sylow three core-quotient classes outside the two normal Hall families. -/
def OddPartTwentySevenNormalResidual (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable 27 G ∧ ¬ HasNormalSylowTwoWithNilpotentComplement 27 G ∧
    HasNormalSylowThreeInBinaryCoreQuotient G

/-- The five odd subgroup classes and the binary action cover count the
normal Sylow three core quotients at odd part 27. -/
theorem gWith_odd_part_twenty_seven_normal_residual_le (a : ℕ) :
    gWith OddPartTwentySevenNormalResidual (2 ^ a * 27) ≤
      ∑ u ∈ Icc 1 (min a 5),
        oddPartTwentySevenNormalTerm (a - u) u := by
  classical
  let n := 2 ^ a * 27
  let U := Icc 1 (min a 5)
  let D (u : ℕ) := primeCubeQuotientCover 3 u (by decide)
  let Q (u : ℕ) (i : (D u).Index) :=
    (D u).kernel i ⋊[(D u).action i] (D u).complement i
  let P (u : ℕ) (G : FiniteGrp.{0}) :=
    ∃ i : (D u).Index, ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
  have hsum : gWith OddPartTwentySevenNormalResidual n ≤
      ∑ u : U, gWith (P u.val) n := by
    apply gWith_le_sum_of_cover
    rintro G hG ⟨_, hno, B, S, hS⟩
    have hB : ¬ B.toSubgroup.Normal := by
      intro hB
      let H : Sylow 3 G := default
      have hnd : ¬ 3 ∣ 2 ^ a := by
        intro h
        have h := Nat.prime_three.dvd_of_dvd_pow h
        omega
      have hH := (sylow_card_index_of_card_eq_prime_pow_mul H (a := 3) (hG.trans (mul_comm _ _)) hnd).1
      exact hno ⟨⟨B, hB⟩, H.toSubgroup, hH, H.isPGroup'.isNilpotent⟩
    obtain ⟨u, hu1, hua, hcore, hQ⟩ := odd_part_twenty_seven_core_data B hG hB
    let : S.toSubgroup.Normal := hS
    obtain ⟨hSCard, hcentral⟩ := odd_part_twenty_seven_core_normal_sylow_selfCentralizing B hG hQ S hS
    obtain ⟨i, ⟨e⟩⟩ := (D u).covers hQ S.toSubgroup hSCard hcentral
    have huP := (D u).binary_le_of_nonempty ⟨i⟩
    have hu5 : u ≤ 5 := by
      by_contra! hu5
      have h64 : (2 : ℕ) ^ 6 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
      exact (by decide : ¬ (2 : ℕ) ^ 6 ≤ 2 * 3 ^ 3) (h64.trans huP)
    refine ⟨⟨u, mem_Icc.mpr ⟨hu1, le_min hua hu5⟩⟩, i, ?_⟩
    change ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore e
  have hcount (u : U) : gWith (P u.val) n ≤ oddPartTwentySevenNormalTerm (a - u.val) u.val := by
    let r := a - u.val
    let W := g (2 ^ r) * 2 ^ (min 3 u.val * r.choose 2 + r * (u.val + 1).choose 2 + 6 * r)
    let : Finite (D u.val).Index := (D u.val).finiteIndex
    let : Fintype (D u.val).Index := Fintype.ofFinite _
    have hua := (mem_Icc.mp u.property).2.trans (min_le_left _ _)
    have hn : 2 ^ r * (27 * 2 ^ u.val) = n := by
      rw [mul_comm (27 : ℕ), ← mul_assoc, ← pow_add]
      dsimp only [r, n]
      rw [Nat.sub_add_cancel hua]
    have hpoint (i : (D u.val).Index) :
        gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n ≤ W := by
      rw [← hn]
      have h := gWith_extensionOfKernelOrder_primeCubeSemidirect_le (by decide : 3 ≠ 2) ((D u.val).action i)
        ((D u.val).card_kernel i) ((D u.val).card_complement i)
        (rank_primeCubeQuotientCover_complement_le_three_of_three_mod_four 3 u.val (by decide) i) r
      simpa only [show (3 : ℕ)^3 = 27 by decide, W, Q, add_comm, add_left_comm, add_assoc] using h
    calc
      _ ≤ ∑ i : (D u.val).Index, gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n :=
        gWith_le_sum_of_cover _ _ _ (fun _ _ h => h)
      _ ≤ ∑ _i : (D u.val).Index, W := sum_le_sum fun i _ => hpoint i
      _ = Nat.card (D u.val).Index * W := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
        rfl
      _ ≤ (2 ^ 23) * W := Nat.mul_le_mul_right _
        ((card_primeCubeQuotientCover_twenty_seven_le u.val).trans (by decide))
      _ = oddPartTwentySevenNormalTerm (a - u.val) u.val := by
        dsimp only [W, oddPartTwentySevenNormalTerm, r]
        rw [pow_add]
        ring
  calc
    _ ≤ ∑ u : U, gWith (P u.val) n := hsum
    _ ≤ ∑ u : U, oddPartTwentySevenNormalTerm (a - u.val) u.val := sum_le_sum fun u _ => hcount u
    _ = ∑ u ∈ U, oddPartTwentySevenNormalTerm (a - u) u := by
      exact U.sum_attach (fun j => oddPartTwentySevenNormalTerm (a - j) j)

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_part_twenty_seven_normal_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_part_twenty_seven_normal_residual_le
