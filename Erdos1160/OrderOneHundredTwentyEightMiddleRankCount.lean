module

public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderOneHundredTwentyEightFastCertificate
public import Erdos1160.OrderOneHundredTwentyEightIndexedRootCount

import Mathlib.Tactic.FinCases

/-!
# Summing the order-128 central cocycle bounds
-/

@[expose] public section

open Finset

namespace Erdos1160

private abbrev RankedRoot (d : ℕ) :=
  {i : Fin 1060 // order64ChartRank (order128Certificate i).parentIndex = d}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem matching_roots (i : Fin 90) :
    order128CertificateParentCount i = (order64OrbitChart i).nonsplitRoots.length ∧
      ∀ j : Fin (order128CertificateParentCount i),
        (order128CertificateForRoot i j).parentIndex = i ∧
          (order128CertificateForRoot i j).parentRoot =
            (order64OrbitChart i).nonsplitRoots[j.val]! := by
  fin_cases i <;> decide +kernel

private theorem rank_root_cover {d : ℕ} (i : Fin 90) (k : ℕ) (hi : order64ChartRank i = d)
    (hk : k ∈ (order64OrbitChart i).nonsplitRoots) :
    ∃ j : RankedRoot d, (order128Certificate j.val).parentIndex = i ∧
      (order128Certificate j.val).parentRoot = k := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hk
  let m : Fin (order128CertificateParentCount i) :=
    ⟨j.val, by rw [(matching_roots i).1]; exact j.isLt⟩
  have hc := (matching_roots i).2 m
  have he : ∃ x : Fin 1060, order128Certificate x = order128CertificateForRoot i m := by
    unfold order128CertificateForRoot
    exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := he
  have hparent : (order128Certificate x).parentIndex = i :=
    (congrArg Order128RootChart.parentIndex hx).trans hc.1
  have hroot : (order128Certificate x).parentRoot = (order64OrbitChart i).nonsplitRoots[j.val]! :=
    (congrArg Order128RootChart.parentRoot hx).trans hc.2
  refine ⟨⟨x, (congrArg order64ChartRank hparent).trans hi⟩, hparent, hroot.trans ?_⟩
  exact getElem!_pos (order64OrbitChart i).nonsplitRoots j.val j.isLt

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem middle_rank_sums :
    (∑ j : RankedRoot 2, 2 ^ (order128Certificate j.val).freeCount) = 2816 ∧
    (∑ j : RankedRoot 3, 2 ^ (order128Certificate j.val).freeCount) = 46864 ∧
    (∑ j : RankedRoot 4, 2 ^ (order128Certificate j.val).freeCount) = 68096 := by
  decide +kernel

/-- The checked fixed-quotient bounds give the numerical caps at ranks two through four. -/
theorem g_one_hundred_twenty_eight_middle_rank_caps_of_certificates
    (hcount : ∀ j : Fin 1060,
      ∀ hf : IsCentralTwoCocycle
        (order64DecodedCocycle (order128Certificate j).parentIndex (order128Certificate j).parentRoot),
      gWith (ExtensionOfKernelOrder 2 (centralTwoModel
        (order64DecodedCocycle (order128Certificate j).parentIndex (order128Certificate j).parentRoot) hf))
        128 ≤ 2 ^ (order128Certificate j).freeCount) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 128 ≤ 2816 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 128 ≤ 46864 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 128 ≤ 68096 := by
  have h := fun (r : ℕ) (hr : r ≤ 4) =>
    g_one_hundred_twenty_eight_rank_le_sum_certificate_counts hr
      (fun j : RankedRoot r => (order128Certificate j.val).parentIndex)
      (fun j => (order128Certificate j.val).parentRoot)
      (fun j => 2 ^ (order128Certificate j.val).freeCount)
      rank_root_cover (fun j => hcount j.val)
  exact ⟨(h 2 (by decide)).trans_eq middle_rank_sums.1,
    (h 3 (by decide)).trans_eq middle_rank_sums.2.1,
    (h 4 (by decide)).trans_eq middle_rank_sums.2.2⟩

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_middle_rank_caps_of_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_eight_middle_rank_caps_of_certificates

end Erdos1160
