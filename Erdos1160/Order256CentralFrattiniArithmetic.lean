module

public import Erdos1160.Order256CentralFrattiniCount

import Mathlib.Tactic.NormNum

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The central Frattini contribution at rank five. -/
theorem order256_rank_five_central_frattini_le :
    gWith (fun P => Group.rank P = 5 ∧ frattini P ≤ center P) 256 ≤ 20787325 := by
  have h : order256CentralFrattiniRankBound 5 ≤ 20787325 := by
    norm_num [order256CentralFrattiniRankBound, Higman.classTwoKernelRankBound,
      Higman.gaussProduct, Higman.glCard, Fin.sum_univ_succ, Fin.prod_univ_succ]
    norm_num [Fin.prod_univ_succ, Nat.choose_succ_succ]
    decide +kernel
  exact (order256_central_frattini_rank_classes_le 5 (by decide)).trans h

/-- The central Frattini contribution at rank six. -/
theorem order256_rank_six_central_frattini_le :
    gWith (fun P => Group.rank P = 6 ∧ frattini P ≤ center P) 256 ≤ 17243534 := by
  have h : order256CentralFrattiniRankBound 6 ≤ 17243534 := by
    norm_num [order256CentralFrattiniRankBound, Higman.classTwoKernelRankBound,
      Higman.gaussProduct, Higman.glCard, Fin.sum_univ_succ, Fin.prod_univ_succ]
    decide +kernel
  exact (order256_central_frattini_rank_classes_le 6 (by decide)).trans h

end Erdos1160

/-- info: 'Erdos1160.order256_rank_five_central_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_central_frattini_le

/-- info: 'Erdos1160.order256_rank_six_central_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_six_central_frattini_le
