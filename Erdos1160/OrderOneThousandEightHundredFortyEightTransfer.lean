module

public import Erdos1160.NormalPrime
public import Mathlib.GroupTheory.Sylow

import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.PrimeActionConjugacy
import Mathlib.GroupTheory.Transfer

/-!
# Transfer from the order-thirty-three normalizer at order 1848

The normalizer centralizes the Sylow eleven subgroup. Transfer gives a
normal complement of order 168, whose automorphism group has order
coprime to eleven. The Sylow eleven subgroup then centralizes the
complement and is normal.
-/

@[expose] public section

namespace Erdos1160

private theorem eleven_not_dvd_card_mulAut_of_card_one_hundred_sixty_eight
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 168) :
    ¬ 11 ∣ Nat.card (MulAut N) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 11 (MulAut N) := default
  have hcap : Nat.card S ≤ 1 := by
    apply (card_sylow_mulAut_le_prod_linear_of_not_dvd_card (by rw [hN]; decide) S).trans
    rw [hN]
    decide +kernel
  intro h
  exact (by decide : ¬ 11 ≤ 1)
    ((Nat.le_of_dvd Nat.card_pos (S.dvd_card_of_dvd_card h)).trans hcap)

/-- A Sylow eleven subgroup with normalizer of order thirty-three is normal at order 1848. -/
theorem has_normal_eleven_of_order1848_normalizer_card_thirty_three
    {G : FiniteGrp.{0}} (P : Sylow 11 G) (hP : Nat.card P = 11 ∧ P.index = 168)
    (hH : Nat.card (Subgroup.normalizer (P : Set G)) = 33) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : IsCyclic P := isCyclic_of_prime_card hP.1
  let : Finite (MulAut P) := Finite.of_injective
    (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let H := Subgroup.normalizer (P : Set G)
  let u := (P : Subgroup G).normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = 10 := by
    rw [IsCyclic.card_mulAut, hP.1, Nat.totient_prime (by decide : Nat.Prime 11)]
  have hu33 : Nat.card u.range ∣ 33 := hH ▸ Subgroup.card_dvd_of_surjective u.rangeRestrict_surjective
  have hu10 : Nat.card u.range ∣ 10 := hAut ▸ u.range.card_subgroup_dvd_card
  have huCard : Nat.card u.range = 1 := Nat.eq_one_of_dvd_coprimes (by decide) hu33 hu10
  have hu : u = 1 := MonoidHom.range_eq_bot_iff.mp (u.range.eq_bot_of_card_eq huCard)
  have hcent : H ≤ Subgroup.centralizer (P : Set G) := by
    intro x hx
    have hxker : (⟨x, hx⟩ : H) ∈ (P : Subgroup G).normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (DFunLike.congr_fun hu ⟨x, hx⟩)
    rw [Subgroup.normalizerMonoidHom_ker] at hxker
    exact hxker
  let N := (MonoidHom.transferSylow P hcent).ker
  have hcomp : N.IsComplement' (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hcent
  have hN : Nat.card N = 168 := hcomp.index_eq_card.symm.trans hP.2
  have hPN : (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
  let f := N.normalizerMonoidHom.comp (Subgroup.inclusion hPN)
  have hf : f = 1 :=
    prime_action_eq_one_of_not_dvd hP.1 (eleven_not_dvd_card_mulAut_of_card_one_hundred_sixty_eight hN) f
  have hpc : (P : Subgroup G) ≤ Subgroup.centralizer (N : Set G) := by
    intro x hx
    have hxker : (⟨x, hPN hx⟩ : Subgroup.normalizer (N : Set G)) ∈ N.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (DFunLike.congr_fun hf ⟨x, hx⟩)
    rw [Subgroup.normalizerMonoidHom_ker] at hxker
    exact hxker
  have hn : N ≤ Subgroup.normalizer (P : Set G) :=
    (Subgroup.le_centralizer_iff.mp hpc).trans (Subgroup.centralizer_le_normalizer _)
  have hnP : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hn Subgroup.le_normalizer))
  exact ⟨P, hnP, hP.1⟩

end Erdos1160

/--
info: 'Erdos1160.has_normal_eleven_of_order1848_normalizer_card_thirty_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_normal_eleven_of_order1848_normalizer_card_thirty_three
