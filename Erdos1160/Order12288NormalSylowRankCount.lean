module

public import Erdos1160.Order6144PositiveQuotientCount
public import Erdos1160.Order6144NormalSylow
import all Erdos1160.Order6144NormalSylow
import all Erdos1160.Order6144RankSixCentralParents
import all Erdos1160.Order6144FullParentCount
import Erdos1160.FrattiniNoncentralIndexTwoCount

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The normal Sylow counts cover the central Frattini kernels and all
generator ranks outside four and five. -/
def Order4096CoveredNormalKernel (P : FiniteGrp.{0}) : Prop :=
  (Group.rank P ≤ 3 ∨ 6 ≤ Group.rank P) ∨ frattini P ≤ center P

private theorem large_rank_index_two_parent (E : FiniteGrp.{0}) (hE : Nat.card E = 4096)
    (hr : 6 ≤ Group.rank E) (hn : ¬ frattini E ≤ center E) :
    ∃ L : FiniteGrp.{0}, Nat.card L = 2048 ∧ Group.rank L + 1 = Group.rank E ∧
      HasFrattiniIndexTwoKernel L E := by
  let d := Group.rank E
  let N := frattini E
  let T := exponentTwoLayer N
  have hE' : Nat.card E = 2 ^ 12 := hE
  let hp := IsPGroup.of_card (p := 2) hE'
  obtain ⟨hd, hN⟩ := card_frattini_of_two_pow_card hE'
  obtain ⟨k, hk⟩ := ((hp.to_subgroup N).to_quotient (T.subgroupOf N)).exists_card_eq
  change T.relIndex N = 2 ^ k at hk
  obtain ⟨t, ht⟩ := (hp.to_subgroup T).exists_card_eq
  have hsum := T.relIndex_mul_card N
  rw [inf_eq_left.mpr (exponentTwoLayer_le N), hk, ht, ← pow_add, hN] at hsum
  have hsum' := Nat.pow_right_injective (by decide : 1 < 2) hsum
  have ht0 : t ≠ 0 := by
    intro he
    have hT : T = ⊥ := Subgroup.card_eq_one.mp (by simpa only [he, pow_zero] using ht)
    apply hn
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hh : ⁅x, y⁆ ∈ T := mem_sup_left (commutator_mem_commutator hx (mem_top y))
    rw [hT, mem_bot] at hh
    exact (commutatorElement_eq_one_iff_mul_comm.mp hh).symm
  have hkd : k < d := by omega
  obtain ⟨H, hi, hm⟩ := exists_index_two_same_frattini_of_layer_index hp k hk hkd
  have hH : Nat.card H = 2048 := by
    have h := H.card_mul_index
    rw [hi, hE] at h
    omega
  have hf : Nat.card (frattini H) = 2 ^ (12 - d) :=
    (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
      (hm ▸ hN)
  obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card (n := 11) hH
  have hsub := Nat.pow_right_injective (by decide : 1 < 2) (he.symm.trans hf)
  exact ⟨FiniteGrp.of H, hH, by change Group.rank H + 1 = d; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩

private def noncentralParentCap (d : ℕ) : ℕ :=
  if d = 5 then 1572844403221790757748736
  else if d = 6 then 17536920196895687388954624
  else if d = 7 then 3525380788710313828548608
  else if d = 8 then 151587266887362122088448
  else if d = 11 then 1
  else (d / 2 + 1) * 2 ^ d *
    2 ^ ((10 - d) * ((d + 1).choose 2 + d) + d * (10 - d).choose 2)

private theorem noncentral_parent_le (d : ℕ) (hm : 5 ≤ d) (hd : d ≤ 11) :
    gWith (fun P => Group.rank P = d ∧ ¬ frattini P ≤ center P) 2048 ≤ noncentralParentCap d := by
  by_cases h5 : d = 5
  · subst d
    have h := Higman.gWith_le_of_order_cover (n := 2048)
      (P := fun P => Group.rank P = 5 ∧ ¬ frattini P ≤ center P)
      (Q := fun P => ¬ Order2048CoveredNormalKernel P ∧ Group.rank P = 5) (by
        rintro P _ ⟨hr, hn⟩
        refine ⟨?_, hr⟩
        simp only [Order2048CoveredNormalKernel, hr, not_or]
        exact ⟨by decide, hn⟩)
    exact h.trans (by simpa only [noncentralParentCap, ite_true, order2048NoncentralRankCount]
      using order2048_rank_five_noncentral_le_positive)
  have hsub : gWith (fun P => Group.rank P = d ∧ ¬ frattini P ≤ center P) 2048 ≤
      gWith (fun P => Group.rank P = d) 2048 :=
    Higman.gWith_le_of_order_cover (fun _ _ h => h.1)
  apply hsub.trans
  interval_cases d
  · contradiction
  · exact order2048_rank_six_center_weighted_le
  · exact order2048_rank_seven_parent_bound
  · exact order2048_rank_eight_parent_bound
  · exact rank_two_group_classes_scalarRoot_le 9 1
  · exact rank_two_group_classes_scalarRoot_le 10 0
  · exact rank_two_group_classes_singleStep_le 11 0

private def noncentralFiberCap (d : ℕ) : ℕ :=
  (2 ^ ((12 - d) * (d - 1)) * (2 ^ (12 - d - 1)) ^ 2) / 2048

private theorem noncentral_fiber_le (L : FiniteGrp.{0}) (hL : Nat.card L = 2048)
    {d : ℕ} (hr : Group.rank L + 1 = d) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) 4096 ≤ noncentralFiberCap d := by
  have hΦ : Nat.card (frattini L) = 2 ^ (12 - d) := by
    rw [(card_frattini_of_two_pow_card (n := 11) hL).2]
    congr 1
    omega
  let C := frattini L ⊓ center L
  have hlt : C < frattini L := inf_lt_left.mpr hn
  obtain ⟨k, hk⟩ := card_dvd_of_le hlt.le
  have htwo : 2 ≤ k := by
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz, Nat.mul_zero] at hk
      exact Nat.card_pos.ne' hk
    have hk1 : k ≠ 1 := by
      intro ho
      rw [ho, Nat.mul_one] at hk
      exact (card_lt_of_lt hlt).ne hk.symm
    omega
  have hcard : Nat.card C * 2 ≤ Nat.card (frattini L) := by
    rw [hk]
    exact Nat.mul_le_mul_left _ htwo
  have hz : 0 < 12 - d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hΦ
    have hlt' : Nat.card C < 1 := (card_lt_of_lt hlt).trans_eq hΦ
    exact (not_lt_of_ge (show 1 ≤ Nat.card C from Nat.card_pos)) hlt'
  have hC : Nat.card C ≤ 2 ^ (12 - d - 1) := by
    have he : 2 ^ (12 - d) = 2 ^ (12 - d - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hΦ, he] at hcard
    exact Nat.le_of_mul_le_mul_right hcard (by decide)
  have h := gWith_frattini_index_two_mul_card_le_noncentral L (IsPGroup.of_card (p := 2) (n := 11) hL) hn
  rw [hL, hΦ, show Group.rank L = d - 1 by omega, ← pow_mul, show 2 * 2048 = 4096 by decide] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2048)).mpr
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC 2)))

private def highRankKernelCap (d : ℕ) : ℕ :=
  centralFrattiniRankBound 12 d +
    (centralFrattiniRankBound 11 (d - 1) * 2 ^ ((12 - d) * d) +
      noncentralParentCap (d - 1) * noncentralFiberCap d)

private theorem high_rank_kernel_le (d : ℕ) (hm : 6 ≤ d) (hd : d ≤ 12) :
    gWith (fun P => Group.rank P = d) 4096 ≤ highRankKernelCap d := by
  let R (b : Bool) (L : FiniteGrp.{0}) := Group.rank L = d - 1 ∧
    (if b then frattini L ≤ center L else ¬ frattini L ≤ center L)
  let V (b : Bool) (E : FiniteGrp.{0}) := ∃ L : FiniteGrp.{0},
    Nat.card L = 2048 ∧ R b L ∧ HasFrattiniIndexTwoKernel L E
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P = d ∧ frattini P ≤ center P, V true, V false]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 4096)
    (P := fun P => Group.rank P = d) (by
      intro E hE hr
      by_cases hc : frattini E ≤ center E
      · exact ⟨0, hr, hc⟩
      · obtain ⟨L, hL, hrL, he⟩ := large_rank_index_two_parent E hE (hr.symm ▸ hm) hc
        have hr' : Group.rank L = d - 1 := by omega
        by_cases hLcent : frattini L ≤ center L
        · exact ⟨1, L, hL, ⟨hr', hLcent⟩, he⟩
        · exact ⟨2, L, hL, ⟨hr', hLcent⟩, he⟩)
  rw [Fin.sum_univ_three] at hcover
  change _ ≤ gWith (F 0) 4096 + gWith (V true) 4096 + gWith (V false) 4096 at hcover
  have hsum (b : Bool) (c : ℕ) (hb : ∀ L : FiniteGrp.{0}, Nat.card L = 2048 → R b L →
      gWith (HasFrattiniIndexTwoKernel L) 4096 ≤ c) :
      gWith (V b) 4096 ≤ gWith (R b) 2048 * c := by
    apply gWith_by_restricted_kernel_le (R b) (fun L E => HasFrattiniIndexTwoKernel L E) 2048 4096 c _ hb
    rintro L L' E e ⟨H, hi, hΦ, ⟨u⟩⟩
    exact ⟨H, hi, hΦ, ⟨e.trans u⟩⟩
  have hcent := hsum true (2 ^ ((12 - d) * d)) (by
    intro L hL hr
    have h := gWith_frattini_index_two_kernel_le L (IsPGroup.of_card (p := 2) (n := 11) hL)
    rw [hL, (card_frattini_of_two_pow_card (n := 11) hL).2, hr.1,
      show 11 - (d - 1) = 12 - d by omega, show d - 1 + 1 = d by omega,
      ← pow_mul, show 2 * 2048 = 4096 by decide] at h
    exact h)
  have hnon := hsum false (noncentralFiberCap d) fun L hL hr =>
    noncentral_fiber_le L hL (by have := hr.1; omega) hr.2
  have hc12 : gWith (F 0) 4096 ≤ centralFrattiniRankBound 12 d := central_frattini_rank_classes_le 12 d hd
  have hc11 : gWith (R true) 2048 ≤ centralFrattiniRankBound 11 (d - 1) :=
    central_frattini_rank_classes_le 11 (d - 1) (by omega)
  have hn11 : gWith (R false) 2048 ≤ noncentralParentCap (d - 1) :=
    noncentral_parent_le _ (by omega) (by omega)
  simpa only [highRankKernelCap, Nat.add_assoc] using hcover.trans
    (Nat.add_le_add (Nat.add_le_add hc12 (hcent.trans (Nat.mul_le_mul_right _ hc11)))
      (hnon.trans (Nat.mul_le_mul_right _ hn11)))

private def coveredKernelCap (d : ℕ) : ℕ :=
  if d ≤ 3 then order2048CoveredRankCap d * 2 ^ ((d + 1).choose 2 + (11 - d) * d)
  else if 6 ≤ d then highRankKernelCap d
  else centralFrattiniRankBound 12 d

private theorem covered_kernel_le (d : ℕ) (hd : d ≤ 12) :
    gWith (fun P => Order4096CoveredNormalKernel P ∧ Group.rank P = d) 4096 ≤ coveredKernelCap d := by
  by_cases hlo : d ≤ 3
  · have h := rank_two_group_classes_le_quotient_classes_mul d (11 - d) 1
    have hp : gWith (fun P => Group.rank P = d) 2048 ≤ order2048CoveredRankCap d :=
      (Higman.gWith_le_of_order_cover (fun _ _ hr => ⟨Or.inl (Or.inl (hr ▸ (hlo.trans (by decide)))), hr⟩)).trans
        (order2048_covered_rank_le d (by omega))
    rw [show d + (11 - d) = 11 by omega] at h
    simp only [show (1 : ℕ).choose 2 = 0 by decide, Nat.mul_zero, Nat.add_zero, Nat.one_mul,
      show (2 : ℕ) ^ 11 = 2048 by decide, show (2 : ℕ) ^ (11 + 1) = 4096 by decide] at h
    exact (Higman.gWith_le_of_order_cover (fun _ _ hP => hP.2)).trans
      (h.trans (by simpa only [coveredKernelCap, ite_eq_left hlo] using Nat.mul_le_mul_right _ hp))
  by_cases hhi : 6 ≤ d
  · rw [coveredKernelCap, ite_eq_right hlo, ite_eq_left hhi]
    exact (Higman.gWith_le_of_order_cover (fun _ _ hP => hP.2)).trans (high_rank_kernel_le d hhi hd)
  rw [coveredKernelCap, ite_eq_right hlo, ite_eq_right hhi]
  exact (Higman.gWith_le_of_order_cover (fun P _ ⟨hP, hr⟩ =>
    ⟨hr, hP.resolve_left (by rw [hr]; omega)⟩)).trans (central_frattini_rank_classes_le 12 d hd)

/-- The two normal Sylow families over central Frattini kernels and over
generator ranks outside four and five have a common class bound. -/
theorem order12288_normal_sylow_covered_le :
    gWith (HasNormalThreeWithComplement Order4096CoveredNormalKernel) 12288 +
      gWith (HasNormalSylowTwoKernel Order4096CoveredNormalKernel) 12288 ≤
        600000000000000000000000000000000000 := by
  let P := Order4096CoveredNormalKernel
  have hP : gWith (HasNormalThreeWithComplement P) 12288 ≤ ∑ d ∈ range 13, 2 ^ d * coveredKernelCap d := by
    apply (normal_three_two_power_classes_le_sum_rank_of_complements 12 P).trans
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_le_sum
    intro d _
    rw [show (fun K : FiniteGrp.{0} => Group.rank K = d.val ∧ P K) =
        (fun K => P K ∧ Group.rank K = d.val) from funext fun _ => propext and_comm]
    exact Nat.mul_le_mul_left _ (covered_kernel_le _ (by omega))
  have hQ : gWith (HasNormalSylowTwoKernel P) 12288 ≤
      ∑ d ∈ range 13, frattiniThreeWeight d * coveredKernelCap d :=
    normal_sylow_two_kernel_le_rank_sum P 12 coveredKernelCap covered_kernel_le
  exact (Nat.add_le_add hP hQ).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order12288_normal_sylow_covered_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order12288_normal_sylow_covered_le
