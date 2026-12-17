module

public import Erdos1160.OrderOneThousandEightReduction

import Erdos1160.FusedInvolutionTransfer
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderOneThousandEightCentralTransfer
import Erdos1160.OrderOneThousandEightFaithfulCore
import Erdos1160.OrderOneThousandEightInvolution
import Erdos1160.OrderOneThousandEightInvolutionIncidence
import Erdos1160.OrderOneThousandEightSmallSylowTwo
import Erdos1160.OrderOneThousandEightSplitWitness
import Erdos1160.SylowCore

/-!
# An upper bound for groups of order 1008

A faithful Sylow seven action leads to a split extension of a simple
group of order 504. The index-two kernel follows from transfer of the
involution in the Sylow seven centralizer.
-/

@[expose] public section

namespace Erdos1160

private theorem faithful_thirty_six_sylow_seven_has_simple_split (G : FiniteGrp.{0})
    (hG : Nat.card G = 1008) (hSeven : HasFaithfulThirtySixSylowSeven G) :
    HasSimpleFiveHundredFourSplit G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 7 G := default
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
  have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 28 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hSeven.1, hG] at h
    omega
  have hno2 : ¬ HasNormalPrime 2 G := by
    rintro ⟨K, hnorm, hK⟩
    let : K.Normal := hnorm
    exact (no_small_normal_subgroups_of_faithful_seven_order_one_thousand_eight G hG hSeven K).1 hK
  have hact : ∃ n : Subgroup.normalizer (P : Set G),
      P.toSubgroup.normalizerMonoidHom n ≠ 1 := by
    by_contra! h
    have hcentral : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
      intro x hx
      have hk : (⟨x, hx⟩ : Subgroup.normalizer (P : Set G)) ∈
          P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr (h ⟨x, hx⟩)
      rw [Subgroup.normalizerMonoidHom_ker] at hk
      exact hk
    rcases normal_three_or_nine_of_order_one_thousand_eight_centralizing_normalizer
      G hG P hSeven.1 hcentral with ⟨K, hnorm, hK⟩ | ⟨K, hnorm, hK⟩
    · let : K.Normal := hnorm
      exact (no_small_normal_subgroups_of_faithful_seven_order_one_thousand_eight G hG hSeven K).2.1 hK
    · let : K.Normal := hnorm
      exact (no_small_normal_subgroups_of_faithful_seven_order_one_thousand_eight G hG hSeven K).2.2.2 hK
  obtain ⟨t, ht, htP, hC, _, htCases⟩ :=
    involution_centralizer_cases_of_order_one_thousand_eight G hG P hSeven.1 hact
  have htC : Nat.card (Subgroup.centralizer ({t} : Set G)) = 28 := by
    rw [htCases.resolve_right hno2]
    exact hN
  have hnum : Nat.card (Sylow 2 G) = 21 ∨ Nat.card (Sylow 2 G) = 63 := by
    rcases sylow_two_count_or_normal_two_of_order_one_thousand_eight G hG P t ht htP hC htC with
      h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno2 h).elim
  obtain ⟨_, hlocal⟩ := order1008_involution_incidence hG P hP ht htP htC hnum
  let T := Subgroup.zpowers t
  have hT : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by
    change Nat.card (Subgroup.zpowers t) = 2 ^ 1
    rw [Nat.card_zpowers, ht, pow_one])
  obtain ⟨S, hTS⟩ := hT.exists_le_sylow
  let tS : S := ⟨t, hTS (Subgroup.mem_zpowers t)⟩
  have hS : Nat.card S = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 4) (k := 63) hG (by decide)).1
  have hsq : tS ^ 2 = 1 := by
    apply Subtype.ext
    change t ^ 2 = 1
    simpa only [ht] using pow_orderOf_eq_one t
  have htS : IsConj t (tS : G) := isConj_iff.mpr ⟨1, by simp [tS]⟩
  have hcent := order1008_involution_centralizer_sylow_two_card hG ht htC S tS htS
  have hfuse (a : G) (ha : a⁻¹ * t * a ∈ (S : Subgroup G)) :
      ∃ s : S, (⟨a⁻¹ * t * a, ha⟩ : S) = s⁻¹ * tS * s := by
    let y : S := ⟨a⁻¹ * t * a, ha⟩
    have hy : IsConj t (y : G) := isConj_iff.mpr ⟨a⁻¹, by simp only [y, inv_inv]⟩
    obtain ⟨b, hb⟩ := isConj_iff.mp ((hlocal S).2 tS y htS hy)
    exact ⟨b⁻¹, by simpa only [inv_inv] using hb.symm⟩
  obtain ⟨H, hnorm, hi, htH⟩ :=
    exists_normal_index_two_of_fused_sylow_sixteen_involution S hS tS hsq hcent hfuse
  let : H.Normal := hnorm
  exact has_simple_five_hundred_four_split_of_index_two_involution G hG hSeven.1 H hi ht htH

/-- There are at most 451,524,544 groups of order 1008 up to isomorphism. -/
theorem g_one_thousand_eight_le : g 1008 ≤ 451524544 :=
  g_one_thousand_eight_le_of_faithful_sylow_count
    ((Higman.gWith_le_of_order_cover faithful_thirty_six_sylow_seven_has_simple_split).trans
      simple_five_hundred_four_split_order_one_thousand_eight_le)

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_eight_le
