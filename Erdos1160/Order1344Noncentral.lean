module

public import Erdos1160.Order1344FaithfulEight
public import Erdos1160.Order1344RegularInvolutionCount
import Mathlib.GroupTheory.Complement

/-!
# The noncentral Sylow seven normalizer at order 1344

A normal kernel of order prime to seven gives an order-eight kernel
or a normal Sylow two subgroup. In the remaining faithful case an
order-168 overgroup of the normalizer gives an action on eight points.
Otherwise the normalizer acts regularly on the twenty-one Sylow two
cosets, and one involution outside it generates the group with it.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

local instance order1344NoncentralPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1344NoncentralPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem order1344_regular_involution_of_trivial_two_core {G : FiniteGrp.{0}}
    (hG : Nat.card G = 1344) (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    (hno : ¬ ∃ L : Subgroup G, normalizer (P : Set G) ≤ L ∧ Nat.card L = 168)
    (Q : Sylow 2 G) (hbot : Q.normalCore = ⊥) : HasOrder1344RegularInvolutionModel G := by
  classical
  let H := normalizer (P : Set G)
  have hH : Nat.card H = 21 := order1344_sylow_seven_normalizer_card hG P hn
  obtain ⟨hQ, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul (a := 6) (k := 21) Q hG (by decide)
  have hComp : H.IsComplement' (Q : Subgroup G) := isComplement'_of_coprime
    (by rw [hH, show Nat.card (Q : Subgroup G) = 64 from hQ, hG])
    (by rw [hH, show Nat.card (Q : Subgroup G) = 64 from hQ]; decide)
  let X := G ⧸ (Q : Subgroup G)
  let a : X := QuotientGroup.mk (1 : G)
  let e₀ : X ≃ Fin 21 := (Finite.equivFin X).trans (finCongr (Q.index_eq_card.symm.trans hi))
  let e := e₀.trans (Equiv.swap (e₀ a) 0)
  have hz : e a = 0 := Equiv.swap_apply_left _ _
  let u := MulAction.toPermHom G X
  have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp
    ((Q : Subgroup G).normalCore_eq_ker.symm.trans hbot)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.permCongrHom.injective.comp hu
  let T := H.map f
  have hT : Nat.card T = 21 := (card_map_of_injective hf).trans hH
  have hact (x : G) : f x 0 = e (QuotientGroup.mk x) := by
    rw [← hz]
    change e.permCongr (u x) (e a) = e (QuotientGroup.mk x)
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    change e (QuotientGroup.mk (x * 1)) = e (QuotientGroup.mk x)
    rw [mul_one]
  have hc : Function.Bijective (fun h : H => f h 0) := by
    simp only [hact]
    exact e.bijective.comp (isComplement_subgroup_right_iff_bijective.mp hComp)
  let eH := H.equivMapOfInjective f hf
  have hreg : Function.Bijective (fun h : T => h.val 0) := by
    have hr := hc.comp eH.symm.bijective
    convert hr using 1
    funext h
    change h.val 0 = f (eH.symm h : G) 0
    exact congrArg (fun z : T => z.val 0) (eH.apply_symm_apply h).symm
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQ]; decide)
  have hx' : orderOf (x : G) = 2 := (Subgroup.orderOf_coe x).trans hx
  have hxH : (x : G) ∉ H := by
    intro h
    have hd := H.orderOf_dvd_natCard h
    rw [hx', hH] at hd
    exact (by decide : ¬ 2 ∣ 21) hd
  have hg := order1344_generated_by_normalizer_and_one hG P hn hno (x : G) hxH
  have hr : T ⊔ zpowers (f x) = f.range := by
    rw [← Subgroup.map_top, ← hg, Subgroup.map_sup, MonoidHom.map_zpowers]
  have hx2 : (x : G) ^ 2 = 1 := by
    simpa only [hx'] using (pow_orderOf_eq_one (x : G))
  have hpow : (f x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  exact ⟨T, hT, hreg, f x, hpow,
    ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr.symm)⟩⟩

/-- Either there is a small normal kernel, or one of two faithful permutation
models covers the noncentral Sylow seven case. -/
theorem order1344_noncentral_cases {G : FiniteGrp.{0}} (hG : Nat.card G = 1344)
    (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    (hcentral : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    HasOrder1344EightSylowQuotient 168 8 G ∨ HasOrder1344Split 448 3 G ∨
      HasOrder1344EightPointModel G ∨ HasOrder1344RegularInvolutionModel G := by
  let H := normalizer (P : Set G)
  have hc := order1344_centralizer_eq_sylow_seven hG P hn hcentral
  by_cases hex : ∃ L : Subgroup G, H ≤ L ∧ Nat.card L = 168
  · obtain ⟨L, hHL, hL⟩ := hex
    let K := L.normalCore
    have hKn : ¬ 7 ∣ Nat.card K := order1344_no_seven_div_card_small_normal hG hn K
      ((card_le_of_le L.normalCore_le).trans_eq hL)
    by_cases hK : Nat.card K = 1
    · have hLi : L.index = 8 := by
        have hh := L.card_mul_index
        rw [hL, hG] at hh
        omega
      let X := G ⧸ L
      let e : X ≃ Fin 8 := (Finite.equivFin X).trans (finCongr (L.index_eq_card.symm.trans hLi))
      let u := MulAction.toPermHom G X
      have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp
        (L.normalCore_eq_ker.symm.trans (K.eq_bot_of_card_eq hK))
      let f := e.permCongrHom.toMonoidHom.comp u
      have hf : Function.Injective f := e.permCongrHom.injective.comp hu
      exact Or.inr (Or.inr (Or.inl (order1344_eight_point_model_of_injective hG P hn L hHL hL f hf)))
    · rcases order1344_quotient_of_any_nontrivial_coprime_normal hG P hn hc K hKn hK with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · let Q : Sylow 2 G := default
    have hQ := (sylow_card_index_of_card_eq_prime_pow_mul (a := 6) (k := 21) Q hG (by decide)).1
    let K := Q.normalCore
    have hKn : ¬ 7 ∣ Nat.card K := by
      intro hd
      have hdQ := card_dvd_of_le Q.normalCore_le
      rw [hQ] at hdQ
      exact (by decide : ¬ 7 ∣ 64) (hd.trans hdQ)
    by_cases hK : Nat.card K = 1
    · exact Or.inr (Or.inr (Or.inr
        (order1344_regular_involution_of_trivial_two_core hG P hn hex Q (K.eq_bot_of_card_eq hK))))
    · rcases order1344_quotient_of_any_nontrivial_coprime_normal hG P hn hc K hKn hK with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end Erdos1160
