module

public import Erdos1160.OddParts
public import Erdos1160.SolvableBinaryCoreLogBound
public import Erdos1160.SolvableRadical

import Erdos1160.NormalPrimeCoreCharacteristic
import Mathlib.GroupTheory.Coset.Card
meta import Lean.Elab.Tactic.Omega

/-!
# Bounding the binary part by reduction to the radical quotient
-/

@[expose] public section

namespace Erdos1160

/-- The largest power of two dividing an order is at most the square of
its odd part. -/
def BinaryPartAtMostOddSquare (n : ℕ) : Prop :=
  2 ^ n.factorization 2 ≤ oddPart n ^ 2

/-- Both the binary part and the odd part multiply on positive orders. -/
theorem BinaryPartAtMostOddSquare.mul {m n : ℕ}
    (hm : BinaryPartAtMostOddSquare m) (hn : BinaryPartAtMostOddSquare n) :
    BinaryPartAtMostOddSquare (m * n) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [BinaryPartAtMostOddSquare, oddPart] at hm
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [BinaryPartAtMostOddSquare, oddPart] at hn
  have hb : 2 ^ (m * n).factorization 2 = 2 ^ m.factorization 2 * 2 ^ n.factorization 2 :=
    Nat.ordProj_mul 2 hm0 hn0
  have ho : oddPart (m * n) = oddPart m * oddPart n := Nat.ordCompl_mul m n 2
  unfold BinaryPartAtMostOddSquare at hm hn ⊢
  rw [hb, ho, mul_pow]
  exact Nat.mul_le_mul hm hn

/-- A binary-part bound by the odd-part square bounds the binary exponent
by twice the binary logarithm floor plus one. -/
theorem BinaryPartAtMostOddSquare.factorization_le_two_log2_oddPart_add_one {n : ℕ}
    (h : BinaryPartAtMostOddSquare n) :
    n.factorization 2 ≤ 2 * (oddPart n).log2 + 1 := by
  have hlt : oddPart n ^ 2 < 2 ^ (2 * ((oddPart n).log2 + 1)) := by
    calc
      _ < (2 ^ ((oddPart n).log2 + 1)) ^ 2 :=
        Nat.pow_lt_pow_left (Nat.lt_log2_self (n := oddPart n)) (by decide)
      _ = _ := by rw [← pow_mul, mul_comm ((oddPart n).log2 + 1) 2]
  unfold BinaryPartAtMostOddSquare at h
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (h.trans_lt hlt)
  omega

local instance binaryCoreRadicalReductionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The solvable quotient estimate in multiplicative form. -/
theorem binaryPartAtMostOddSquare_of_solvable_coreFree
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hcore : ∀ P : Sylow 2 G, P.normalCore = ⊥) :
    BinaryPartAtMostOddSquare (Nat.card G) := by
  have hn : 0 < Nat.card G := Nat.card_pos
  have hodd := odd_oddPart hn.ne'
  have hlog := sylow_two_exponent_le_log_sq_of_solvable_coreFree
    (two_pow_mul_oddPart (Nat.card G)).symm hodd hcore
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlog).trans
    (Nat.pow_log_le_self 2 (pow_ne_zero 2 hodd.pos.ne'))

/-- In a core-free group the solvable radical also has trivial binary
core. Its solvable bound reduces the order estimate to the quotient
by the radical. -/
theorem binaryPartAtMostOddSquare_of_radical_quotient
    {G : Type*} [Group G] [Finite G]
    (hcore : ∀ P : Sylow 2 G, P.normalCore = ⊥)
    (hQ : BinaryPartAtMostOddSquare (Nat.card (G ⧸ solvableRadical G))) :
    BinaryPartAtMostOddSquare (Nat.card G) := by
  let R := solvableRadical G
  let P : Sylow 2 G := default
  have hnormal (N : Subgroup G) (hN : N.Normal) (hNp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hN
    have hle : N ≤ P.normalCore := Subgroup.normal_le_normalCore.mpr (hNp.le_sylow_of_normal P)
    exact le_bot_iff.mp (hcore P ▸ hle)
  have hRcore (T : Sylow 2 R) : T.normalCore = ⊥ :=
    no_normal_p_subgroup_of_normal_subgroup R hnormal T.normalCore
      (T.isPGroup'.to_le T.normalCore_le)
  have hR := binaryPartAtMostOddSquare_of_solvable_coreFree hRcore
  rw [(solvableRadical G).card_eq_card_quotient_mul_card_subgroup]
  exact hQ.mul hR

end Erdos1160

/-- info: 'Erdos1160.binaryPartAtMostOddSquare_of_radical_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binaryPartAtMostOddSquare_of_radical_quotient
