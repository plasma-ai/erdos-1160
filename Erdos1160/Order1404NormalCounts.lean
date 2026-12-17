module

public import Erdos1160.Order1404Sylow

import Erdos1160.AbelianExtensionSylowCount
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderSevenHundredTwo
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SplitActionCount

import all Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Normal subgroups at order 1404

Normal subgroups of orders thirteen, two, and four are counted using
quotient orders 108, 702, and 351 respectively.
-/

@[expose] public section

namespace Erdos1160

/-- A normal Sylow thirteen subgroup gives at most 10,692 classes. -/
theorem gWith_order1404_normal_thirteen_le : gWith (HasNormalPrime 13) 1404 ≤ 10692 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact (normal_prime_classes_le 13 108 (by decide)).trans
    (Nat.mul_le_mul_left 108 g_one_hundred_eight_le_99)

/-- A normal subgroup of order two gives at most 37,120 classes. -/
theorem gWith_order1404_normal_two_le : gWith (HasNormalPrime 2) 1404 ≤ 37120 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : gWith (HasNormalPrime 2) (2 * 702) ≤ 2 * g 702 := by
    apply normal_prime_le_of_fixed_quotient_bound 2 702 2
    intro Q hQ
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have h := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at h
      exact h
    have h := prime_kernel_extensions_le_of_sylow_restriction 2 351 1 1 Q hQ (by decide) hAction
    rw [hQ] at h
    exact h
  exact h.trans (Nat.mul_le_mul_left 2 g_seven_hundred_two_le)

private theorem card_actions_on_four_at_351_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 4) (hQ : Nat.card Q = 351) : Nat.card (Q →* MulAut N) ≤ 1296 := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut N) ≤ 6 :=
    Nat.le_of_dvd (by decide) (card_mulAut_prime_square_dvd Nat.prime_two hN)
  have hrank : Group.rank Q ≤ 4 := by
    obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset Q)
    have hlen : (351 : ℕ).primeFactorsList.length = 4 := by decide +kernel
    exact (Group.rank_le hs).trans (by simpa [hQ, hlen] using hcard)
  calc
    _ ≤ Nat.card (MulAut N) ^ Group.rank Q := card_monoidHom_le_card_pow_rank
    _ ≤ 6 ^ Group.rank Q := Nat.pow_le_pow_left hAut _
    _ ≤ 1296 := Nat.pow_le_pow_right (by decide : 0 < 6) hrank

private theorem order1404_fixed_four_extensions_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 351) : gWith (ExtensionOfKernelOrder 4 Q) 1404 ≤ 2592 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  have ⟨hP, hidx⟩ : Nat.card P = 2 ^ 0 ∧ P.index = 351 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 0) (k := 351) hQ (by decide)
  have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) 4 1404 1296
  refine (h (fun N N' E e hS => ⟨changeKernel e hS.some⟩) ?_).trans_eq ?_
  · intro N hN
    let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
    have hbound := gWith_abelian_extension_le_of_action_cover N Q (p := 2) (n := 0)
      (P : Subgroup Q) hP (by rw [hN, hidx]; decide) Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN, hQ] at hbound
    change gWith (fun E => Nonempty (GroupExtension N E Q)) 1404 ≤
      Nat.card (Q →* MulAut N) * 1 at hbound
    exact hbound.trans (by simpa only [Nat.mul_one] using card_actions_on_four_at_351_le N Q hN hQ)
  · rw [show g 4 = 2 from g_prime_sq Nat.prime_two]

/-- A normal subgroup of order four gives at most 375,840 classes. -/
theorem gWith_order1404_normal_four_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 1404 ≤
      375840 := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4
  let B (G : FiniteGrp.{0}) :=
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 351 ∧ True ∧ ExtensionOfKernelOrder 4 Q G
  have hcover : classesWith A 1404 ⊆ classesWith B 1404 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 351 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have hB := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    4 351 2592 (fun Q hQ _ => order1404_fixed_four_extensions_le Q hQ)
  have hg : gWith (fun _ => True) 351 = g 351 := by simp [gWith, g]
  rw [hg] at hB
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hB.trans (Nat.mul_le_mul_right 2592 g_three_hundred_fifty_one_le))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1404_normal_thirteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1404_normal_thirteen_le

/-- info: 'Erdos1160.gWith_order1404_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1404_normal_two_le

/-- info: 'Erdos1160.gWith_order1404_normal_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1404_normal_four_le
