module

public import Erdos1160.Definitions
public import Erdos1160.OrderFifteenHundredSylow

import Erdos1160.AbelianExtensionSylowCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.OrderSixty
import Erdos1160.OrderTwelve
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.QuinaryFrattini
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SplitActionCount
import Erdos1160.SylowActionCount
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The group count at order 1500

A normal subgroup of order 25 gives extensions over a quotient of order 60.
A normal Sylow subgroup of order 125 gives split extensions over a complement
of order 12. Normalizing a Sylow two action bounds each family.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem split_order1500_fixed_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 125) (hQ : Nat.card Q = 12) :
    gWith (HasSplitPresentation N Q) 1500 ≤ 128 ^ 2 * 125 ^ 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* MulAut N) := Finite.of_injective
    (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let S : Sylow 2 (MulAut N) := default
  let A := {φ : Q →* MulAut N // ∀ x : P, φ x ∈ S}
  have hcard : Nat.card A ≤ Nat.card S ^ 2 * Nat.card (MulAut N) := by
    have h := card_sylow_normalized_actions_le P S
    rw [hQ, show (12 : ℕ).factorization 2 = 2 by decide +kernel,
      show (∑ q ∈ (12 : ℕ).primeFactors.erase 2, (12 : ℕ).factorization q) = 1 by
        decide +kernel, pow_one] at h
    exact h
  have hAut : Nat.card (MulAut N) ≤ 125 ^ 3 := by
    have h := card_mulAut_le_card_pow_rank N
    rw [hN] at h
    exact h.trans (Nat.pow_le_pow_right (by decide)
      (rank_le_of_card_prime_pow N Nat.prime_five (a := 3) hN))
  apply gWith_split_le_of_representatives
  refine ⟨A, inferInstance, Subtype.val, hcard.trans (Nat.mul_le_mul ?_ hAut), ?_⟩
  · exact Nat.pow_le_pow_left (card_sylow_two_mulAut_order_one_hundred_twenty_five_le hN S) _
  · intro φ
    obtain ⟨a, ha⟩ := exists_conj_normalized_sylow_action P S φ
    exact ⟨⟨(MulAut.conj a).toMonoidHom.comp φ, ha⟩,
      ⟨SemidirectProduct.congr' a (MulEquiv.refl Q)⟩⟩

private theorem order1500_twenty_five_fixed_extension_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 25) (hQ : Nat.card Q = 60) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) 1500 ≤ 32 ^ 2 * 480 ^ 2 * 25 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hN
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let S : Sylow 2 (MulAut N) := default
  let R : Sylow 5 Q := default
  let A : Set (Q →* MulAut N) := {φ | ∀ x : P, φ x ∈ S}
  have hAut : Nat.card (MulAut N) ≤ 480 :=
    Nat.le_of_dvd (by decide) (card_mulAut_prime_square_dvd Nat.prime_five hN)
  have hcard : Nat.card A ≤ 32 ^ 2 * 480 ^ 2 := by
    have h := card_sylow_normalized_actions_le P S
    rw [hQ, show (60 : ℕ).factorization 2 = 2 by decide +kernel,
      show (∑ q ∈ (60 : ℕ).primeFactors.erase 2, (60 : ℕ).factorization q) = 2 by
        decide +kernel] at h
    exact h.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_left (card_sylow_two_mulAut_twenty_five_le hN S) _)
      (Nat.pow_le_pow_left hAut _))
  obtain ⟨hR, hidx⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 12) hQ (by decide)
  have hcop : (Nat.card N).Coprime R.index := by rw [hN, hidx]; decide
  have h := gWith_abelian_extension_le_of_action_cover N Q R.toSubgroup hR hcop A
    (fun _ E => exists_conj_normalized_sylow_action P S E.quotientAction)
  rw [hN, hQ] at h
  exact h.trans (Nat.mul_le_mul_right 25 hcard)

private theorem order1500_twenty_five_extensions_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 60) :
    gWith (ExtensionOfKernelOrder 25 Q) 1500 ≤ 11796480000 := by
  have h := gWith_by_kernel_le (fun N G => Nonempty (GroupExtension N G Q))
    25 1500 (32 ^ 2 * 480 ^ 2 * 25)
    (fun N N' G e hS => ⟨changeKernel e hS.some⟩)
    (fun N hN => order1500_twenty_five_fixed_extension_le N Q hN hQ)
  rw [show g 25 = 2 from g_prime_sq Nat.prime_five] at h
  exact h

/-- At most 1462097920000 isomorphism classes have order 1500. -/
theorem g_fifteen_hundred_le : g 1500 ≤ 1462097920000 := by
  let A (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 60 ∧ True ∧
    ExtensionOfKernelOrder 25 Q G
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 125 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 12 ∧ True ∧ HasSplitPresentation N Q G
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1500} ⊆
      classesWith A 1500 ∪ classesWith B 1500 := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1500_normal_twenty_five_or_one_twenty_five hG with
      ⟨N, hNnormal, hN⟩ | ⟨N, hNnormal, hN⟩
    · let : N.Normal := hNnormal
      have hQ : Nat.card (G ⧸ N) = 60 := by
        rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
      exact Or.inl ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
        hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
    · let : N.Normal := hNnormal
      have hidx : N.index = 12 := by rw [N.index_eq_card_div, hG, hN]
      have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
      obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q,
        hQ.symm.index_eq_card.symm.trans hidx, trivial, _,
        ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  have hA : gWith A 1500 ≤ 29 * 11796480000 := by
    have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
      25 60 11796480000 (fun Q hQ _ => order1500_twenty_five_extensions_le Q hQ)
    have hg : gWith (fun _ => True) 60 = g 60 := by simp [gWith, g]
    rw [hg] at h
    exact h.trans (Nat.mul_le_mul_right _ g_sixty_le_twenty_nine)
  have hB : gWith B 1500 ≤ 5 * (7 * (128 ^ 2 * 125 ^ 3)) := by
    have h := gWith_split_le_of_kernel_and_complement_bounds 125 12 1500
      (128 ^ 2 * 125 ^ 3) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun N Q hN hQ _ => split_order1500_fixed_le N Q hN hQ)
    exact h.trans (Nat.mul_le_mul g_one_hundred_twenty_five_le_five
      (Nat.mul_le_mul_right _ g_twelve_le_seven))
  calc
    _ ≤ (classesWith A 1500 ∪ classesWith B 1500).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith A 1500 + gWith B 1500 := Set.ncard_union_le _ _
    _ ≤ 1462097920000 := Nat.add_le_add hA hB

end Erdos1160

/-- info: 'Erdos1160.g_fifteen_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_fifteen_hundred_le
