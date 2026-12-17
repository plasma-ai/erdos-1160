module

public import Erdos1160.BinaryDirectFactorRankTransfer
public import Erdos1160.Order256CentralFrattiniArithmetic
public import Erdos1160.Order256RankSixNoncentralCount
public import Erdos1160.Order1536RankSixCyclicFrattiniActionRange
public import Erdos1160.Order1536RankSixNonabelianFrattini
public import Erdos1160.Order256RankFiveNoncentralElementaryFrattini
public import Erdos1160.Order256RankFiveMixedAbelianFrattini
public import Erdos1160.Order256RankFiveCyclicFrattini
public import Erdos1160.Order256RankFourCount
public import Erdos1160.Order512RankThreeVerifiedCount
public import Erdos1160.OrderTwoFiftySixRankSevenCount
public import Erdos1160.OrderTwoHundredFiftySixRankTwo

import all Erdos1160.OrderEight
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.IntervalCases

/-!
# An order-256 count from generator ranks

The known low and high ranks leave ranks five and six. Adding a direct
factor of order two transfers two of their Frattini counts to checked
order-512 families.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private theorem rank_at_most_one_order256_le :
    gWith (fun P => Group.rank P ≤ 1) 256 ≤ 1 := by
  let K := FiniteGrp.of (Multiplicative (ZMod 256))
  let : IsCyclic K := inferInstanceAs (IsCyclic (Multiplicative (ZMod 256)))
  have hK : Nat.card K = 256 := by
    change Nat.card (Multiplicative (ZMod 256)) = 256
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcover : classesWith (fun P => Group.rank P ≤ 1) 256 ⊆ {cls K} := by
    rintro _ ⟨P, ⟨hP, hrank⟩, rfl⟩
    have hzero : Group.rank P ≠ 0 := by
      intro hz
      have hcard := Finite.card_le_one_iff_subsingleton.mpr (Group.rank_eq_zero_iff.mp hz)
      omega
    obtain ⟨s, hs, hgen⟩ := Group.rank_spec P
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    let : IsCyclic P := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨x, by simpa only [Subgroup.zpowers_eq_closure, Finset.coe_singleton] using hgen⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff P K).mpr ⟨mulEquivOfCyclicCardEq (hP.trans hK.symm)⟩)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private theorem pGroup_of_prod_order256 {P : FiniteGrp.{0}} (hP : Nat.card P = 256) :
    IsPGroup 2 (P × CentralTwo) := by
  apply IsPGroup.of_card (n := 9)
  simp [Nat.card_prod, hP, CentralTwo]

private theorem order256_rank_five_nonabelian_frattini_le :
    gWith (fun P => Group.rank P = 5 ∧ ¬ IsMulCommutative (frattini P)) 256 ≤ 67108864 := by
  refine (gWith_le_of_prod_centralTwo_cover (Q := RankSixNonabelianFrattini) 256 ?_).trans
    order512_rank_six_nonabelian_frattini_classes_le
  rintro P hP ⟨hr, hn⟩
  let hprod := pGroup_of_prod_order256 hP
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  let e := frattiniProdCentralTwoEquiv hprod
  refine ⟨(rank_prod_centralTwo hp hprod).trans (congrArg (· + 1) hr), ?_⟩
  intro h
  apply hn
  have hcomm : IsMulCommutative (frattini (P × CentralTwo)) := h
  refine ⟨⟨fun a b => e.injective ?_⟩⟩
  simp only [map_mul]
  exact hcomm.is_comm.comm (e a) (e b)

private theorem order256_rank_five_restricted_le_of_mixed_frattini (R : FiniteGrp.{0} → Prop) (B : ℕ)
    (hB : gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P ∧ R P) 256 ≤ B) :
    gWith (fun P => Group.rank P = 5 ∧ R P) 256 ≤ 88453245 + B := by
  let F : Fin 5 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P = 5 ∧ frattini P ≤ center P,
      fun P => Group.rank P = 5 ∧ ¬ IsMulCommutative (frattini P),
      fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* CyclicKernelEight) ∧
        ¬ frattini P ≤ center P,
      RankFiveNoncentralElementaryFrattini,
      fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
        ¬ frattini P ≤ center P ∧ R P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 256)
    (P := fun P => Group.rank P = 5 ∧ R P) (by
    rintro P hP ⟨hr, hR⟩
    by_cases hc : frattini P ≤ center P
    · exact ⟨0, hr, hc⟩
    by_cases hab : IsMulCommutative (frattini P)
    · let : IsMulCommutative (frattini P) := hab
      have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
      have hΦ : Nat.card (frattini P) = 8 := by
        have hcard := (frattini P).card_mul_index
        rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at hcard
        omega
      rcases order_eight_abelian_models (frattini P) hΦ with hC | hM | hE
      · exact ⟨2, hr, hC, hc⟩
      · exact ⟨4, hr, hM, hc, hR⟩
      · exact ⟨3, hr, hE, hc⟩
    · exact ⟨1, hr, hab⟩)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact h.trans ((Nat.add_le_add order256_rank_five_central_frattini_le
    (Nat.add_le_add order256_rank_five_nonabelian_frattini_le
      (Nat.add_le_add order256_rank_five_cyclic_noncentral_frattini_le
        (Nat.add_le_add order256_rank_five_noncentral_elementary_frattini_le hB)))).trans_eq (by omega))

private theorem order256_rank_five_le_of_mixed_frattini (B : ℕ)
    (hB : gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P) 256 ≤ B) :
    gWith (fun P => Group.rank P = 5) 256 ≤ 88453245 + B := by
  simpa only [and_true] using order256_rank_five_restricted_le_of_mixed_frattini (fun _ => True) B
    (by simpa only [and_true] using hB)

/-- The rank-five mixed abelian family whose Frattini subgroup is noncentral. -/
def RankFiveMixedNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧ ¬ frattini P ≤ center P

/-- The other rank-five groups of order 256 have a combined bound of 88,453,245. -/
theorem order256_rank_five_without_mixed_frattini_le :
    gWith (fun P => Group.rank P = 5 ∧ ¬ RankFiveMixedNoncentralFrattini P) 256 ≤ 88453245 := by
  have hzero : gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P ∧ ¬ RankFiveMixedNoncentralFrattini P) 256 ≤ 0 := by
    have hemp : {P : FiniteGrp.{0} | Nat.card P = 256 ∧
        (Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
          ¬ frattini P ≤ center P ∧ ¬ RankFiveMixedNoncentralFrattini P)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro P ⟨_, hr, hK, hc, hno⟩
      exact hno ⟨hr, hK, hc⟩
    rw [gWith, hemp, Set.image_empty, Set.ncard_empty]
  simpa only [Nat.add_zero] using
    order256_rank_five_restricted_le_of_mixed_frattini (fun P => ¬ RankFiveMixedNoncentralFrattini P) 0 hzero

/-- The order-256 count from bounds on the remaining two noncentral
Frattini families. -/
theorem order256_count_le_of_mixed_and_rank_six_bounds (B C : ℕ)
    (hB : gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P) 256 ≤ B)
    (hC : gWith (fun P => Group.rank P = 6 ∧ ¬ frattini P ≤ center P) 256 ≤ C) :
    g 256 ≤ 554917901 + B + C := by
  let F : Fin 9 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P ≤ 1, fun P => Group.rank P = 2, fun P => Group.rank P = 3,
      fun P => Group.rank P = 4, fun P => Group.rank P = 5,
      fun P => Group.rank P = 6 ∧ frattini P ≤ center P,
      fun P => Group.rank P = 6 ∧ ¬ frattini P ≤ center P,
      fun P => Group.rank P = 7, fun P => Group.rank P = 8]
  have hg : g 256 = gWith (fun _ => True) 256 := by simp [gWith, g]
  rw [hg]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 256) (P := fun _ => True) (by
    intro P hP _
    have hr := rank_le_of_card_two_pow P (a := 8) hP
    generalize hd : Group.rank P = d at hr
    interval_cases d
    · exact ⟨0, hd.le.trans (by decide)⟩
    · exact ⟨0, hd.le⟩
    · exact ⟨1, hd⟩
    · exact ⟨2, hd⟩
    · exact ⟨3, hd⟩
    · exact ⟨4, hd⟩
    · by_cases hc : frattini P ≤ center P
      · exact ⟨5, hd, hc⟩
      · exact ⟨6, hd, hc⟩
    · exact ⟨7, hd⟩
    · exact ⟨8, hd⟩)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact h.trans ((Nat.add_le_add rank_at_most_one_order256_le
    (Nat.add_le_add order256_rank_two_classes_le
      (Nat.add_le_add order256_rank_three_le
        (Nat.add_le_add order256_rank_four_le
          (Nat.add_le_add (order256_rank_five_le_of_mixed_frattini B hB)
            (Nat.add_le_add order256_rank_six_central_frattini_le
              (Nat.add_le_add hC (Nat.add_le_add
                g_two_fifty_six_rank_seven_le_five_hundred_twelve
                g_two_fifty_six_rank_eight_le_one)))))))).trans_eq (by omega))

/-- The same finite count with the earlier numeric allowance. -/
theorem order256_count_le_of_noncentral_frattini (B C : ℕ)
    (hB : gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P) 256 ≤ B)
    (hC : gWith (fun P => Group.rank P = 6 ∧ ¬ frattini P ≤ center P) 256 ≤ C) :
    g 256 ≤ 4854046733 + B + C :=
  (order256_count_le_of_mixed_and_rank_six_bounds B C hB hC).trans (by omega)

/-- There are at most 1,966,301,197 isomorphism classes of groups of order 256. -/
theorem order256_count_le_1966301197 : g 256 ≤ 1966301197 :=
  (order256_count_le_of_mixed_and_rank_six_bounds _ _
    order256_rank_five_mixed_abelian_noncentral_frattini_le
    order256_rank_six_noncentral_frattini_classes_le).trans (by decide +kernel)

/-- The order-256 count also satisfies the earlier allowance. -/
theorem order256_count_le : g 256 ≤ 6265430029 :=
  order256_count_le_1966301197.trans (by decide)

/-- The order-256 count fits the uniform allowance for mixed Sylow extensions. -/
theorem order256_count_le_two_pow36 : g 256 ≤ 2 ^ 36 :=
  order256_count_le.trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order256_count_le_of_noncentral_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_count_le_of_noncentral_frattini

/-- info: 'Erdos1160.order256_count_le_two_pow36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_count_le_two_pow36

/-- info: 'Erdos1160.order256_count_le_1966301197' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_count_le_1966301197
