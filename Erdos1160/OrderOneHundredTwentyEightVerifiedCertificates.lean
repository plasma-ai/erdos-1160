module

public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock00
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock01
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock02
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock03
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock04
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock05
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock06
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock07
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock08
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock09
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock10
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock11
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock12
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock13
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock14
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock15
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock16
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock17
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock18
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock19
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock20
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock21
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock22
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock23
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock24
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock25
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock26
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock27
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock28
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock29
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock30
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock31
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock32
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock33
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock34
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock35
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock36
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock37
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock38
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock39
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock40
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock41
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock42
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock43
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock44
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock45
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock46
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock47
public import Erdos1160.OrderOneHundredTwentyEightCheckedBlock48
public import Erdos1160.OrderOneHundredTwentyEightMiddleRankCount

import Mathlib.Tactic.FinCases

/-!
# Verified order-128 quotient extension counts
-/

@[expose] public section

namespace Erdos1160

private theorem checked_block (b : Fin 49) (i : Fin (order128CertificateBlock b).size) :
    (order128CertificateBlock b)[i.val]!.Checked := by
  fin_cases b
  · exact order128CheckedBlock00 i
  · exact order128CheckedBlock01 i
  · exact order128CheckedBlock02 i
  · exact order128CheckedBlock03 i
  · exact order128CheckedBlock04 i
  · exact order128CheckedBlock05 i
  · exact order128CheckedBlock06 i
  · exact order128CheckedBlock07 i
  · exact order128CheckedBlock08 i
  · exact order128CheckedBlock09 i
  · exact order128CheckedBlock10 i
  · exact order128CheckedBlock11 i
  · exact order128CheckedBlock12 i
  · exact order128CheckedBlock13 i
  · exact order128CheckedBlock14 i
  · exact order128CheckedBlock15 i
  · exact order128CheckedBlock16 i
  · exact order128CheckedBlock17 i
  · exact order128CheckedBlock18 i
  · exact order128CheckedBlock19 i
  · exact order128CheckedBlock20 i
  · exact order128CheckedBlock21 i
  · exact order128CheckedBlock22 i
  · exact order128CheckedBlock23 i
  · exact order128CheckedBlock24 i
  · exact order128CheckedBlock25 i
  · exact order128CheckedBlock26 i
  · exact order128CheckedBlock27 i
  · exact order128CheckedBlock28 i
  · exact order128CheckedBlock29 i
  · exact order128CheckedBlock30 i
  · exact order128CheckedBlock31 i
  · exact order128CheckedBlock32 i
  · exact order128CheckedBlock33 i
  · exact order128CheckedBlock34 i
  · exact order128CheckedBlock35 i
  · exact order128CheckedBlock36 i
  · exact order128CheckedBlock37 i
  · exact order128CheckedBlock38 i
  · exact order128CheckedBlock39 i
  · exact order128CheckedBlock40 i
  · exact order128CheckedBlock41 i
  · exact order128CheckedBlock42 i
  · exact order128CheckedBlock43 i
  · exact order128CheckedBlock44 i
  · exact order128CheckedBlock45 i
  · exact order128CheckedBlock46 i
  · exact order128CheckedBlock47 i
  · exact order128CheckedBlock48 i

private theorem block_size (b : Fin 49) :
    (order128CertificateBlock b).size = min 22 (1060 - b.val * 22) := by
  fin_cases b <;> decide +kernel

private theorem checked_certificate (j : Fin 1060) : (order128Certificate j).Checked := by
  let b : Fin 49 := ⟨j.val / 22, by omega⟩
  have h : Fin.ofNat 49 (j.val / 22) = b := by
    apply Fin.ext
    change j.val / 22 % 49 = j.val / 22
    exact Nat.mod_eq_of_lt b.isLt
  let i : Fin (order128CertificateBlock b).size := ⟨j.val % 22, by
    rw [block_size]
    dsimp only [b]
    omega⟩
  unfold order128Certificate
  rw [h]
  exact checked_block b i

/-- All required order-64 roots give the numerical order-128 rank caps. -/
theorem g_one_hundred_twenty_eight_middle_rank_caps :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 128 ≤ 2816 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 128 ≤ 46864 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 128 ≤ 68096 :=
  g_one_hundred_twenty_eight_middle_rank_caps_of_certificates fun j hf =>
    (order128Certificate j).extension_count_le_of_prefix_products
      (order128Certificate j).rightProducts (checked_certificate j) hf

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_middle_rank_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_eight_middle_rank_caps

end Erdos1160
