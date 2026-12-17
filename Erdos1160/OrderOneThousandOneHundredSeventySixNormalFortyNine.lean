module

public import Erdos1160.Classes

import Erdos1160.OrderTwentyFourTight
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount
import Erdos1160.SylowActionCount

/-!
# The normal Sylow seven family at order 1176

The kernel has order 49 and the complement has order 24. Conjugating
an action puts its restriction to a Sylow two subgroup into a fixed
Sylow two subgroup of the kernel automorphism group.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_order_forty_nine_twenty_four_split_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 49) (hQ : Nat.card Q = 24) :
    gWith (HasSplitPresentation N Q) 1176 ≤ 32 ^ 3 * 2016 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let P : Sylow 2 Q := default
  let S : Sylow 2 (MulAut N) := default
  let A := {φ : Q →* MulAut N // ∀ x : P, φ x ∈ S}
  let : Finite A := Finite.of_injective (fun φ : A => (φ.1 : Q → MulAut N))
    (fun φ ψ h => Subtype.ext (DFunLike.coe_injective h))
  have hcard : Nat.card A ≤ 32 ^ 3 * 2016 := by
    have h := card_sylow_normalized_actions_le P S
    have htwo : (24 : ℕ).factorization 2 = 3 := by decide +kernel
    have hodd : ((24 : ℕ).primeFactors.erase 2).sum (24 : ℕ).factorization = 1 := by
      decide +kernel
    rw [hQ, htwo, hodd, pow_one] at h
    have hAut : Nat.card (MulAut N) ≤ 2016 :=
      Nat.le_of_dvd (by decide : 0 < 2016) (card_mulAut_prime_square_dvd Nat.prime_seven hN)
    exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (card_sylow_two_mulAut_forty_nine_le hN S) 3) hAut)
  refine gWith_split_le_of_representatives N Q 1176 (32 ^ 3 * 2016)
    ⟨A, inferInstance, (fun φ => φ.1), hcard, ?_⟩
  intro φ
  obtain ⟨a, ha⟩ := exists_conj_normalized_sylow_action P S φ
  let ψ : Q →* MulAut N := (MulAut.conj a).toMonoidHom.comp φ
  have hψ (x : P) : ψ x ∈ S := ha x
  exact ⟨⟨ψ, hψ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) a (MulEquiv.refl Q)⟩⟩

/-- At most 2,378,170,368 classes of order 1176 have a normal subgroup of order forty-nine. -/
theorem gWith_normal_forty_nine_order_one_thousand_one_hundred_seventy_six_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1176 ≤
      2378170368 := by
  have hg49 : gWith (fun _ => True) 49 = 2 := by
    rw [show gWith (fun _ => True) 49 = g 49 by simp [gWith, g]]
    exact g_prime_sq Nat.prime_seven
  have h := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 49) (c := 24) (B := 32 ^ 3 * 2016) (by decide) (by decide)
    (fun N Q hN _ hQ => gWith_order_forty_nine_twenty_four_split_le N Q hN hQ)
  have hclasses : HasNormalSubgroupWith (fun _ => True) 49 =
      (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) := by
    funext G
    simp [HasNormalSubgroupWith]
  rw [hclasses, hg49] at h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_twenty_four_le_eighteen))

end Erdos1160

/--
info: 'Erdos1160.gWith_normal_forty_nine_order_one_thousand_one_hundred_seventy_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_forty_nine_order_one_thousand_one_hundred_seventy_six_le
