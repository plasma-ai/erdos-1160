module

public import Erdos1160.Classes

import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount
import Erdos1160.SylowActionCount

/-!
# Split actions on a kernel of order forty-nine

When a complement has order eight times an odd prime, conjugation
puts the image of its Sylow two subgroup into one fixed Sylow subgroup
of the kernel automorphism group.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_order_forty_nine_split_le (N Q : FiniteGrp.{0}) {c : ℕ}
    (hN : Nat.card N = 49) (hQ : Nat.card Q = c)
    (htwo : c.factorization 2 = 3) (hodd : (c.primeFactors.erase 2).sum c.factorization = 1) :
    gWith (HasSplitPresentation N Q) (49 * c) ≤ 32 ^ 3 * 2016 := by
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
    rw [hQ, htwo, hodd, pow_one] at h
    have hAut : Nat.card (MulAut N) ≤ 2016 :=
      Nat.le_of_dvd (by decide : 0 < 2016) (card_mulAut_prime_square_dvd Nat.prime_seven hN)
    exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (card_sylow_two_mulAut_forty_nine_le hN S) 3) hAut)
  refine gWith_split_le_of_representatives N Q (49 * c) (32 ^ 3 * 2016)
    ⟨A, inferInstance, (fun φ => φ.1), hcard, ?_⟩
  intro φ
  obtain ⟨a, ha⟩ := exists_conj_normalized_sylow_action P S φ
  let ψ : Q →* MulAut N := (MulAut.conj a).toMonoidHom.comp φ
  have hψ (x : P) : ψ x ∈ S := ha x
  exact ⟨⟨ψ, hψ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) a (MulEquiv.refl Q)⟩⟩

/-- Bound the normal order-forty-nine family with complements of order eight
times an odd prime using the complement count and normalized actions. -/
theorem gWith_normal_forty_nine_le_of_complement_factorization {c : ℕ}
    (hcop : Nat.Coprime 49 c) (htwo : c.factorization 2 = 3)
    (hodd : (c.primeFactors.erase 2).sum c.factorization = 1) :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) (49 * c) ≤
      2 * (g c * (32 ^ 3 * 2016)) := by
  have hg49 : gWith (fun _ => True) 49 = 2 := by
    rw [show gWith (fun _ => True) 49 = g 49 by simp [gWith, g]]
    exact g_prime_sq Nat.prime_seven
  have h := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 49) (B := 32 ^ 3 * 2016) (by decide) hcop
    (fun N Q hN _ hQ => gWith_order_forty_nine_split_le N Q hN hQ htwo hodd)
  have hclasses : HasNormalSubgroupWith (fun _ => True) 49 =
      (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) := by
    funext G
    simp [HasNormalSubgroupWith]
  rwa [hclasses, hg49] at h

end Erdos1160

/--
info: 'Erdos1160.gWith_normal_forty_nine_le_of_complement_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_forty_nine_le_of_complement_factorization
