module

public import Erdos1160.Order9828InvolutionCentralizer
import Erdos1160.OrderFourAndSix
import all Erdos1160.Order1980Simple
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.FixedPointFree

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

local instance order9828PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem order9828_sq_eq_one (hG : Nat.card G = 9828) (x : G) (hx : x ^ 4 = 1) :
    x ^ 2 = 1 := by
  have hd : Nat.card (zpowers x) ∣ 2 ^ 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr hx
  obtain ⟨T, hT⟩ := (isPGroup_iff_card_dvd_pow.mpr (⟨2, hd⟩ : ∃ n, Nat.card (zpowers x) ∣ 2 ^ n)).exists_le_sylow
  obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 2457) hG (by decide)
  have hn : ¬ IsCyclic T := fun h =>
    noncentral_sylow_normalizer_of_simple T (by rw [hc]; decide) (by rw [hi]; decide)
      (h.normalizer_le_centralizer (by rw [hG]; decide +kernel))
  rcases order_four_models T hc with h | h <;> obtain ⟨e⟩ := h
  · exact (hn ((MulEquiv.isCyclic e).mpr inferInstance)).elim
  let y : T := ⟨x, hT (mem_zpowers x)⟩
  have hy : y ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, pow_two, IsKleinFour.mul_self]
  exact congrArg Subtype.val hy

/-- A Klein four subgroup cannot act freely away from the identity of an odd
subgroup. Each fixed-point-free involution acts by inversion. -/
theorem order9828_four_not_dvd_normalizer (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 9828) (hns : ¬ Group.IsSolvable G) (K : Subgroup G)
    (hK : 1 < Nat.card K) (hcop : (Nat.card K).Coprime 28) :
    ¬4 ∣ Nat.card (normalizer (K : Set G)) := by
  classical
  intro hfour
  let N := normalizer (K : Set G)
  obtain ⟨T,hT⟩ := Sylow.exists_subgroup_card_pow_prime (G := N) 2 (n := 2) hfour
  let i : T →* G := N.subtype.comp T.subtype
  have hi : Function.Injective i := N.subtype_injective.comp T.subtype_injective
  have ht (t : T) : t ^ 2 = 1 := by
    have h4 : t ^ 4 = 1 := by
      change t ^ (2 ^ 2 : ℕ) = 1
      rw [← hT]
      exact pow_card_eq_one'
    apply hi
    rw [map_pow,map_one]
    exact order9828_sq_eq_one hG _ (by rw [← map_pow,h4,map_one])
  let f := K.normalizerMonoidHom.comp T.subtype
  have hfree (t : T) (hne : t ≠ 1) : MonoidHom.FixedPointFree (f t) := by
    intro z hz
    have ho : orderOf (i t) = 2 := (orderOf_injective i hi t).trans (orderOf_eq_prime (ht t) hne)
    have he : i t * (z : G) * (i t)⁻¹ = z := congrArg Subtype.val hz
    have hm : (z : G) ∈ centralizer ({i t} : Set G) := mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp he).symm
    have hd := (centralizer ({i t} : Set G)).orderOf_dvd_natCard hm
    rw [order9828_involution_centralizer G hG hns _ ho,Subgroup.orderOf_coe] at hd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_natCard z) hd))
  have hinv (t : T) (hne : t ≠ 1) : ⇑(f t) = (·⁻¹) := by
    apply (hfree t hne).coe_eq_inv_of_involutive
    intro z
    change ((f t) * (f t)) z = z
    rw [← map_mul,← pow_two,ht,map_one,MulAut.one_apply]
  let : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hK
  obtain ⟨z,hz⟩ := exists_ne (1 : K)
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (by
    apply le_antisymm _ bot_le
    intro t hmem
    by_contra h
    have hne : t ≠ 1 := fun he => h (he ▸ one_mem _)
    exact hz (hfree t hne z (by rw [MonoidHom.mem_ker.mp hmem,MulAut.one_apply])))
  let b (t : T) : Bool := decide (t = 1)
  have hb : Function.Injective b := by
    intro t u he
    by_cases h : t = 1
    · have hu : u = 1 := by simpa [b,h] using he.symm
      exact h.trans hu.symm
    · have hu : u ≠ 1 := by simpa [b,h] using he.symm
      apply hf
      exact MulEquiv.ext fun z => congrFun ((hinv t h).trans (hinv u hu).symm) z
  have hh := Nat.card_le_card_of_injective b hb
  rw [hT] at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_bool] at hh
  omega

end Erdos1160.SeedFourteen
