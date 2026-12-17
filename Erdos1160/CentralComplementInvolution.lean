module

public import Erdos1160.PrimeCentralizerComplement

import Erdos1160.PrimeFixedDegree

/-!
# A central involution of a normalizer

A Sylow two-subgroup of a normalizer fixes an even number of
elements in each invariant subgroup of even order. The fixed
subgroup therefore contains an involution.
-/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.CharacterRows

theorem central_complement_involution {G : Type} [Group G] [Finite G] (K N : Subgroup G)
    (hN : ∀ g ∈ N, ∀ x ∈ K, g * x * g⁻¹ ∈ K) (he : 2 ∣ Nat.card K) :
    ∃ y : K, orderOf y = 2 ∧ ∀ a : ℕ, 2 ^ a ∣ Nat.card N →
      2 ^ a * Nat.card (ConjClasses.mk y.val).carrier ∣ Nat.card G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 N := default
  let D := S.toSubgroup.map N.subtype
  have hd : D ≤ normalizer (K : Set G) := by
    rintro _ ⟨g, _, rfl⟩
    apply mem_normalizer_iff.mpr
    intro k
    refine ⟨hN _ g.property k, fun hk => ?_⟩
    simpa only [Subgroup.subtype_apply, inv_inv, inv_mul_cancel_left, mul_assoc,
      inv_mul_cancel, mul_one] using
      hN _ (N.inv_mem g.property) _ hk
  let := MulDistribMulAction.compHom K (K.normalizerMonoidHom.comp (Subgroup.inclusion hd))
  let F : Subgroup K :=
    { carrier := fixedPoints D K
      one_mem' := fun g => smul_one g
      mul_mem' := fun {y z} hy hz g => by rw [smul_mul', hy g, hz g]
      inv_mem' := fun {y} hy g => by rw [smul_inv', hy g] }
  have hm : Nat.card K ≡ Nat.card F [MOD 2] :=
    (S.isPGroup'.map N.subtype).card_modEq_card_fixedPoints K
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := F) 2
    (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr he)))
  refine ⟨y.val, (Subgroup.orderOf_coe y).trans hy, fun a ha => ?_⟩
  have hc : D ≤ centralizer ({y.val.val} : Set G) := by
    intro g hg
    have hf : (⟨g, hg⟩ : D) • y.val = y.val := y.property _
    have h : g * y.val.val * g⁻¹ = y.val.val := congrArg Subtype.val hf
    exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h)
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left a
  rw [← S.card_mul_index] at ha
  have hD : 2 ^ a ∣ Nat.card D := by
    rw [show Nat.card D = Nat.card S from card_map_of_injective N.subtype_injective]
    exact hcop.dvd_of_dvd_mul_right ha
  rw [← ConjClasses.nat_card_carrier_mul_card_centralizer y.val.val, mul_comm (2 ^ a)]
  exact Nat.mul_dvd_mul_left _ (hD.trans (card_dvd_of_le hc))

end Erdos1160.CharacterRows
