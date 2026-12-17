module

public import Erdos1160.ElevenCycleInvolutionSign
public import Erdos1160.OrderTwoHundredSixtyFourCore

import Erdos1160.FourSylowThree
public import Erdos1160.SplitActionCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow eleven action at order 264

An element inducing inversion on a Sylow eleven subgroup gives an odd
permutation of the twelve Sylow subgroups. The sign kernel then has
order 132, where the characteristic Sylow eleven subgroup would be
normal in the whole group. Thus a nonnormal Sylow eleven subgroup has
centralizing normalizer and a transfer complement of order 24.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

set_option maxHeartbeats 1000000 in
private theorem normalizer_eleven_inverter_is_odd
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 11)]
    [Fintype (Sylow 11 G)] [DecidableEq (Sylow 11 G)]
    (P : Sylow 11 G) (hP : ∀ Q : Sylow 11 G, Nat.card Q = 11)
    (hcount : Nat.card (Sylow 11 G) = 12)
    (hH : Nat.card (Subgroup.normalizer (P : Set G)) = 22)
    (s : Subgroup.normalizer (P : Set G))
    (hs : (P : Subgroup G).normalizerMonoidHom s ≠ 1) :
    Perm.sign (MulAction.toPermHom G (Sylow 11 G) ((s ^ 11 : _) : G)) = -1 := by
  classical
  let ρ := MulAction.toPermHom G (Sylow 11 G)
  let H := Subgroup.normalizer (P : Set G)
  let f := (P : Subgroup G).normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card (hP P)
  have hAut : Nat.card (MulAut P) = 10 := by rw [IsCyclic.card_mulAut, hP P]; decide
  have hβH : orderOf (f s) ∣ 22 := hH ▸
    (orderOf_map_dvd f s).trans (orderOf_dvd_natCard s)
  have hβAut : orderOf (f s) ∣ 10 := hAut ▸ orderOf_dvd_natCard (f s)
  have hβ : f s ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hβH hβAut)
  let t : H := s ^ 11
  have hα : f t = f s := by
    change f (s ^ 11) = f s
    rw [map_pow]
    calc
      f s ^ 11 = f s ^ (2 * 5 + 1) := congrArg (fun k : ℕ => f s ^ k) (by decide)
      _ = f s := by rw [pow_add, pow_mul, hβ, one_pow, one_mul, pow_one]
  let α := f t
  have hαne : α ≠ 1 := by rw [show α = f s from hα]; exact hs
  have hαpow : α ^ 2 = 1 := by change f t ^ 2 = 1; rw [hα]; exact hβ
  have hαfun (x : P) : α (α x) = x := by
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
      DFunLike.congr_fun hαpow x
  let : Fact (Nat.card P).Prime := ⟨by rw [hP P]; exact Fact.out⟩
  let F : Subgroup P := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have hF : F = ⊥ := by
    refine F.eq_bot_or_eq_top_of_prime_card.resolve_right ?_
    intro htop
    apply hαne
    apply MulEquiv.ext
    intro x
    have hx : x ∈ F := htop ▸ Subgroup.mem_top x
    exact hx
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [hP P])
  have hrF : α r * r ∈ F := by
    change α (α r * r) = α r * r
    rw [map_mul, hαfun, mul_comm' r (α r)]
  have hr1 : α r * r = 1 := by rwa [hF, Subgroup.mem_bot] at hrF
  have hconj : (t : G) * (r : G) * (t : G)⁻¹ = (r : G)⁻¹ :=
    congrArg Subtype.val (mul_eq_one_iff_eq_inv.mp hr1)
  have hrG : orderOf (r : G) = 11 := (Subgroup.orderOf_coe r).trans hr
  have hρne : ρ (r : G) ≠ 1 := by
    intro h
    have hd := not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [hcount]; decide)
    let x : ρ.ker := ⟨r, MonoidHom.mem_ker.mpr h⟩
    have hx : orderOf x = 11 := (Subgroup.orderOf_coe x).symm.trans hrG
    have hxdiv := orderOf_dvd_natCard x
    rw [hx] at hxdiv
    exact hd hxdiv
  have hrpow : (r : G) ^ 11 = 1 := by simpa only [hrG] using pow_orderOf_eq_one (r : G)
  have hρr : orderOf (ρ (r : G)) = 11 :=
    orderOf_eq_prime (by rw [← map_pow, hrpow, map_one]) hρne
  have ht2 : t ^ 2 = 1 := by
    change (s ^ 11) ^ 2 = 1
    rw [← pow_mul]
    have hsdiv : orderOf s ∣ 22 := by simpa only [hH] using orderOf_dvd_natCard s
    exact orderOf_dvd_iff_pow_eq_one.mp hsdiv
  have hρt : ρ (t : G) ^ 2 = 1 := by
    rw [← map_pow]
    have he : (t : G) ^ 2 = 1 := congrArg Subtype.val ht2
    rw [he, map_one]
  have hρconj : ρ (t : G) * ρ (r : G) = (ρ (r : G))⁻¹ * ρ (t : G) := by
    have hx := congrArg ρ hconj
    simp only [map_mul, map_inv] at hx
    exact mul_inv_eq_iff_eq_mul.mp hx
  exact sign_involution_inverting_eleven_cycle
    ((Nat.card_eq_fintype_card (α := Sylow 11 G)).symm.trans hcount)
      (ρ (r : G)) (ρ (t : G)) hρr hρt hρconj

/-- A group of order 264 has a normal subgroup of order eleven or is
a split extension of an order-24 kernel by a cyclic group of order eleven. -/
theorem order_two_hundred_sixty_four_sylow_cases (G : FiniteGrp.{0})
    (hG : Nat.card G = 264) :
    HasNormalPrime 11 G ∨ ∃ N : FiniteGrp.{0}, Nat.card N = 24 ∧
      HasSplitPresentation N (FiniteGrp.of (CyclicPrime 11)) G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 24 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 24) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 24 := (hP P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 11 G
  have hcases : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 := by
    have h : ∀ d : Fin 25, (d : ℕ) ∣ 24 → (d : ℕ) ≡ 1 [MOD 11] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 12 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
  rcases hcases with h | h
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let H := Subgroup.normalizer (P : Set G)
  have hH : Nat.card H = 22 := by
    have hh := H.card_mul_index
    change Nat.card H * (Subgroup.normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, h, hG] at hh
    omega
  by_cases hc : H ≤ Subgroup.centralizer (P : Set G)
  · let : IsCyclic P := isCyclic_of_prime_card (hP P).1
    let N := (MonoidHom.transferSylow P hc).ker
    have hN : N.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hc
    have hC : Nat.card (CyclicPrime 11) = 11 := by simp [CyclicPrime]
    let eP : P ≃* CyclicPrime 11 := mulEquivOfPrimeCardEq (hP P).1 hC
    let e := (SemidirectProduct.mulEquivSubgroup hN).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl N) eP)
    exact Or.inr ⟨FiniteGrp.of N, hN.index_eq_card.symm.trans (hP P).2, _, ⟨e⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : H, (P : Subgroup G).normalizerMonoidHom s ≠ 1 := by
    by_contra! htriv
    apply hc
    intro x hx
    have hxker : (⟨x, hx⟩ : H) ∈ (P : Subgroup G).normalizerMonoidHom.ker := htriv ⟨x, hx⟩
    rwa [Subgroup.normalizerMonoidHom_ker] at hxker
  classical
  let : Fintype (Sylow 11 G) := Fintype.ofFinite _
  have hs := normalizer_eleven_inverter_is_odd P (fun Q => (hP Q).1) h hH s hs
  let η := Perm.sign.comp (MulAction.toPermHom G (Sylow 11 G))
  let x : G := ((s ^ 11 : H) : G)
  have hx : η x = -1 := hs
  have hRle : Nat.card η.range ≤ 2 := by
    have hUnits : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
    simpa only [Subgroup.card_top, hUnits] using
      η.range.card_le_of_le (show η.range ≤ ⊤ from le_top)
  have hR : Nat.card η.range = 2 := by
    by_contra! hn
    let : Subsingleton η.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hh : η x = 1 := congrArg Subtype.val (Subsingleton.elim (η.rangeRestrict x) 1)
    rw [hx] at hh
    exact (by decide : (-1 : ℤˣ) ≠ 1) hh
  have hprod := Subgroup.card_ker_mul_card_range η
  rw [hR, hG] at hprod
  have hK : Nat.card η.ker = 132 := by omega
  have hNormal : ∃ Q : Subgroup η.ker, Q.Normal ∧ Nat.card Q = 11 :=
    exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of η.ker) hK
  obtain ⟨Q, hQ, hQcard⟩ := hNormal
  let T : Sylow 11 η.ker := Sylow.ofCard Q (by rw [hQcard, hK]; decide +kernel)
  let : Q.Characteristic := T.characteristic_of_normal hQ
  let R := Q.map η.ker.subtype
  have hRcard : Nat.card R = 11 := (Subgroup.card_map_of_injective η.ker.subtype_injective).trans hQcard
  let S : Sylow 11 G := Sylow.ofCard R (by rw [hRcard, hG]; decide +kernel)
  have hRn : R.Normal := inferInstanceAs (Q.map η.ker.subtype).Normal
  let : Unique (Sylow 11 G) := S.unique_of_normal hRn
  have hOne : Nat.card (Sylow 11 G) = 1 := Nat.card_unique
  omega

/--
info: 'Erdos1160.order_two_hundred_sixty_four_sylow_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_two_hundred_sixty_four_sylow_cases

end Erdos1160
