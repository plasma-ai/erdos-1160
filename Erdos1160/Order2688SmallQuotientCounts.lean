module

public import Erdos1160.Order672Count

import Erdos1160.NormalAbelianHallCount
import Erdos1160.OrderThreeHundredThirtySix
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.Order2688KleinQuotient
import all Erdos1160.RestrictedQuotientExtensionCount

/-!
# The order-672 quotient bound for order 2688

The prime and Klein kernels use the sharper counts at orders 336 and 168.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Klein672 := Multiplicative (ZMod 2 × ZMod 2)

private theorem gWith_order672_normal_two_le_sharp : gWith (HasNormalPrime 2) 672 ≤ 96116736 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 336 1024 fun Q hQ => by
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at ha
      exact ha
    have hext := prime_kernel_extensions_le_of_sylow_restriction 2 21 4 1 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 1024 g_three_hundred_thirty_six_le_93864)

private theorem gWith_order672_normal_klein_le_sharp :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
      Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2))) 672 ≤ 137625600 := by
  let P (Q G : FiniteGrp.{0}) := Nonempty (GroupExtension Klein672 G Q)
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 168 ∧ P Q G
  have hsub : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
      Nat.card N = 4 ∧ Nonempty (N ≃* Klein672)) 672 ⊆ classesWith B 672 := by
    rintro _ ⟨G, ⟨hG, N, hNn, hN, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNn
    have hQ : Nat.card (G ⧸ N) = 168 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    let U := extensionOfQuotient N (MulEquiv.refl (G ⧸ N))
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, ⟨changeKernel e.symm U⟩⟩, rfl⟩
  have hcount : gWith B 672 ≤ g 168 * 98304 := by
    apply gWith_by_kernel_le P
    · rintro Q Q' G e ⟨U⟩
      exact ⟨changeQuotient e.symm U⟩
    · exact gWith_order672_fixed_klein_quotient_le
  exact (Set.ncard_le_ncard hsub (classesWith_finite B 672)).trans
    (hcount.trans (Nat.mul_le_mul_right 98304 g_one_hundred_sixty_eight_le_1400))

/-- There are at most 233,897,440 isomorphism classes of groups of order 672. -/
theorem g_order672_le_233897440 : g 672 ≤ 233897440 := by
  let A := classesWith (HasNormalPrime 7) 672
  let B := classesWith (HasNormalPrime 2) 672
  let C := classesWith (HasNormalPrime 3) 672
  let D := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
    Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2))) 672
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 672} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hnorm : HasNormalPrime 7 G
    · exact Or.inl (Or.inl (Or.inl ⟨G, ⟨hG, hnorm⟩, rfl⟩))
    obtain ⟨f, hK⟩ := order672_sylow_seven_action hG hnorm
    rcases order672_small_normal_kernel_cases G f.ker hK with h | h | h
    · exact Or.inl (Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (((A ∪ B) ∪ C) ∪ D).ncard := Set.ncard_le_ncard hcover
      ((((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)).union
        (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard + D.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
    _ ≤ 233897440 := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add gWith_order672_normal_seven_le gWith_order672_normal_two_le_sharp)
        gWith_order672_normal_three_le) gWith_order672_normal_klein_le_sharp

end Erdos1160

/-- info: 'Erdos1160.g_order672_le_233897440' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order672_le_233897440
