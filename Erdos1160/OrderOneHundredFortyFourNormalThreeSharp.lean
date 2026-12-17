module

public import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.LargeOddPartPartition
import Erdos1160.OrderFortyEight
import Erdos1160.OrderFortyEightNormalTwo
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderThreeExtensionTransfer
import Erdos1160.OrderThreeSection
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# Normal order-three kernels with no normal subgroup of order nine
-/

@[expose] public section

namespace Erdos1160

private theorem nonnormal_three_forty_eight_count : gWith (fun G => ¬ HasNormalThree G) 48 ≤ 21 := by
  have hpart : oddPart 48 = 3 := by
    have hfac : (48 : ℕ).factorization 2 = 4 := by
      rw [show (48 : ℕ) = 2 ^ 4 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (3 : ℕ)), add_zero]
    simp [oddPart, hfac]
  have hsplit : g 48 = gWith HasNormalThree 48 + gWith (fun G => ¬ HasNormalThree G) 48 := by
    simpa only [hpart, Nat.prime_three, true_and, HasNormalThree] using
      g_eq_normal_odd_prime_add_other 48
  have h := g_forty_eight_le_split_counts
  have ht := normal_sylow_two_nonnormal_three_forty_eight_classes_le g_sixteen_le_fourteen
  omega

private theorem fixed_forty_eight_quotient_count (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 48) :
    gWith (ExtensionOfKernelOrder 3 Q) 144 ≤ 48 := by
  obtain ⟨z, hz, hi, hrestr⟩ := exists_order_three_action_restriction_of_card_forty_eight Q hQ
  apply gWith_order_three_extensions_le_of_codes Q hQ (fun _ S => S.orderThreeCube z)
  intro E E' S T ha hc
  exact GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup
    (S.orderThreeSection z) (T.orderThreeSection z)
    (S.orderThreeSection_one hz) (T.orderThreeSection_one hz)
    S.quotientActionOfCommKernel S.conjAct_eq_quotientActionOfCommKernel_comp
    (by rw [ha]; exact T.conjAct_eq_quotientActionOfCommKernel_comp)
    (Subgroup.zpowers z) (hrestr _) (by rw [hi]; decide)
    (GroupExtension.orderThreeSection_factorSet_eq_of_cube_eq S T hz hc)

/-- A normal subgroup of order three without a normal subgroup of order
nine forces a nonnormal Sylow three in the quotient. -/
theorem normal_three_without_normal_nine_order144_le :
    gWith (fun G => HasNormalThree G ∧
      ¬ ∃ M : Subgroup G, M.Normal ∧ Nat.card M = 9) 144 ≤ 1008 := by
  let R (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧
    ¬ HasNormalThree Q ∧ ExtensionOfKernelOrder 3 Q G
  have hcover : classesWith (fun G => HasNormalThree G ∧
      ¬ ∃ M : Subgroup G, M.Normal ∧ Nat.card M = 9) 144 ⊆ classesWith R 144 := by
    rintro _ ⟨G, ⟨hG, ⟨N, hNn, hN⟩, hno⟩, rfl⟩
    let : N.Normal := hNn
    have hQ : Nat.card (G ⧸ N) = 48 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    have hQnonormal : ¬ HasNormalThree (FiniteGrp.of (G ⧸ N)) := by
      rintro ⟨T, hTn, hT⟩
      let U : Subgroup (G ⧸ N) := T
      let hUn : U.Normal := hTn
      have hU : Nat.card U = 3 := hT
      apply hno
      refine ⟨U.comap (QuotientGroup.mk' N), hUn.comap _, ?_⟩
      rw [card_quotient_preimage N U, hN, hU]
    refine ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, hQnonormal, ?_⟩, rfl⟩
    exact hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun G => ¬ HasNormalThree G)
    3 48 48 (fun Q hQ _ => fixed_forty_eight_quotient_count Q hQ)
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 48 nonnormal_three_forty_eight_count))

end Erdos1160

/-- info: 'Erdos1160.normal_three_without_normal_nine_order144_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_without_normal_nine_order144_le
