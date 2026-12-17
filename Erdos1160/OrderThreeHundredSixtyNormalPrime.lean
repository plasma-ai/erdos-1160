module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.NormalPrime
public import Erdos1160.RestrictedQuotientExtensionCount

import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NormalAbelianHallCount
import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.SylowCore

/-!
# Prime normal kernels at order 360

Restriction to a Sylow subgroup counts extensions over cyclic kernels of
orders two and three. The usual coprime complement bound handles order five.
-/

@[expose] public section

namespace Erdos1160

private theorem cyclicPrime_card (p : ℕ) : Nat.card (CyclicPrime p) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem prime_kernel_extensions_le_of_sylow_restriction (p m a A : ℕ) [Fact p.Prime]
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = p ^ a * m) (hm : ¬ p ∣ m)
    (hA : Nat.card (Q →* MulAut (CyclicPrime p)) ≤ A) :
    gWith (ExtensionOfKernelOrder p Q) (p * Nat.card Q) ≤ A * p ^ (a + 1).choose 2 := by
  let P : Sylow p Q := default
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hQ hm
  have hcop : (Nat.card (CyclicPrime p)).Coprime (P : Subgroup Q).index := by
    rw [cyclicPrime_card, hindex]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm
  have hpred : ExtensionOfKernelOrder p Q = fun (E : FiniteGrp.{0}) => Nonempty (GroupExtension (CyclicPrime p) E Q) := by
    funext E
    apply propext
    constructor
    · rintro ⟨N, hN, ⟨S⟩⟩
      exact ⟨changeKernel (mulEquivOfPrimeCardEq (cyclicPrime_card p) hN) S⟩
    · rintro ⟨S⟩
      exact ⟨FiniteGrp.of (CyclicPrime p), cyclicPrime_card p, ⟨S⟩⟩
  have hbound := gWith_abelian_extension_le_of_action_cover (CyclicPrime p) Q (P : Subgroup Q) hP hcop
    Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
  rw [cyclicPrime_card, Nat.card_congr (Equiv.Set.univ _)] at hbound
  rw [hpred]
  exact hbound.trans (Nat.mul_le_mul_right _ hA)

private theorem normal_prime_le_of_fixed_quotient_bound (p q B : ℕ) [Fact p.Prime]
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q → gWith (ExtensionOfKernelOrder p Q) (p * q) ≤ B) :
    gWith (HasNormalPrime p) (p * q) ≤ B * g q := by
  let A (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ True ∧ ExtensionOfKernelOrder p Q E
  have hcover : classesWith (HasNormalPrime p) (p * q) ⊆ classesWith A (p * q) := by
    rintro _ ⟨G, ⟨hG, N, hnormal, hN⟩, rfl⟩
    let : N.Normal := hnormal
    have hQ : Nat.card (G ⧸ N) = q := by
      have h := N.card_mul_index
      rw [N.index_eq_card, hN, hG] at h
      exact Nat.mul_left_cancel (Fact.out : p.Prime).pos h
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True) p q B
    (fun Q hQ _ => hB Q hQ)
  have hg : gWith (fun _ => True) q = g q := by simp [gWith, g]
  rw [hg, mul_comm (g q) B] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans h

private theorem cyclicPrime_aut_card (p : ℕ) [Fact p.Prime] : Nat.card (MulAut (CyclicPrime p)) = p - 1 := by
  let : IsCyclic (CyclicPrime p) := isCyclic_of_prime_card (cyclicPrime_card p)
  rw [IsCyclic.card_mulAut, cyclicPrime_card, Nat.totient_prime (Fact.out : p.Prime)]

/-- At most 1608 classes of order 360 have a normal subgroup of order two. -/
theorem normal_two_three_hundred_sixty_classes_le : gWith (HasNormalPrime 2) 360 ≤ 1608 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 180 8 fun Q hQ => by
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at ha
      exact ha
    have hext := prime_kernel_extensions_le_of_sylow_restriction 2 45 2 1 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 8 g_one_hundred_eighty_le)

/-- At most 4,608 classes of order 360 have a normal subgroup of order three. -/
theorem normal_three_three_hundred_sixty_classes_le_4608 : gWith HasNormalThree 360 ≤ 4608 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_le_of_fixed_quotient_bound 3 120 96 fun Q hQ => by
    have hr : Group.rank Q ≤ 5 := by
      obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset Q)
      have hc : (Nat.card Q).primeFactorsList.length = 5 := by rw [hQ]; decide +kernel
      exact (Group.rank_le hs).trans (by simpa [hc] using hcard)
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 32 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 3))
      rw [cyclicPrime_aut_card] at ha
      exact ha.trans (Nat.pow_le_pow_right (by decide : 0 < 3 - 1) hr)
    have hext := prime_kernel_extensions_le_of_sylow_restriction 3 40 1 32 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 96 g_one_hundred_twenty_le_forty_eight)

/-- The order-120 count also supplies the original normal-three estimate. -/
theorem normal_three_three_hundred_sixty_classes_le : gWith HasNormalThree 360 ≤ 28512 :=
  normal_three_three_hundred_sixty_classes_le_4608.trans (by decide)

/-- At most 3,600 classes of order 360 have a normal subgroup of order five. -/
theorem normal_five_three_hundred_sixty_classes_le_3600 : gWith (HasNormalPrime 5) 360 ≤ 3600 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (normal_prime_classes_le 5 72 (by decide)).trans
    (Nat.mul_le_mul_left 72 g_seventy_two_le_fifty)

/-- The order-72 count also supplies the original normal-five estimate. -/
theorem normal_five_three_hundred_sixty_classes_le : gWith (HasNormalPrime 5) 360 ≤ 20952 :=
  normal_five_three_hundred_sixty_classes_le_3600.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.normal_three_three_hundred_sixty_classes_le_4608' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_three_hundred_sixty_classes_le_4608

/-- info: 'Erdos1160.normal_five_three_hundred_sixty_classes_le_3600' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_five_three_hundred_sixty_classes_le_3600

/-- info: 'Erdos1160.normal_two_three_hundred_sixty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_three_hundred_sixty_classes_le

/-- info: 'Erdos1160.normal_three_three_hundred_sixty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_three_hundred_sixty_classes_le

/-- info: 'Erdos1160.normal_five_three_hundred_sixty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_five_three_hundred_sixty_classes_le
