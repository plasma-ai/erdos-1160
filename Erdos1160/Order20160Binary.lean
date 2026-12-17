module

public import Erdos1160.FixedFreeCubeOrderSixteen
public import Erdos1160.Order20160Involutions

import all Erdos1160.Order1040InvolutionBudget

/-!
# Centralizers and odd automorphisms of two-subgroups

An involution has a Sylow two-subgroup as centralizer. In particular
an element of odd prime order normalizing a two-subgroup acts freely
away from the identity.
-/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order20160

set_option maxHeartbeats 2600000

local instance binaryPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {G : FiniteGrp.{0}}

theorem two_size (hG : Nat.card G = 20160) (S : Sylow 2 G) : Nat.card S = 64 :=
  (sylow_card_index_of_card_eq_prime_pow_mul S (a := 6) (k := 315) hG (by decide)).1

theorem centralizer_size (hG : Nat.card G = 20160) (h : Remaining G)
    {x : G} (hx : orderOf x = 2) : Nat.card (centralizer ({x} : Set G)) = 64 := by
  let : IsSimpleGroup G := h.1
  obtain ⟨z, _, hc, hall⟩ := involution_class hG h.2.2.2.2.1
  exact (card_centralizer_eq_of_isConj (hall x hx)).symm.trans hc

theorem common_sylow (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) (hd : 2 ∣ Nat.card D) (A B : Subgroup G)
    (ha : A ≤ centralizer (D : Set G)) (hb : B ≤ centralizer (D : Set G)) :
    ∃ P : Sylow 2 G, A ≤ P.toSubgroup ∧ B ≤ P.toSubgroup := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 hd
  have hc := centralizer_size hG h ((orderOf_coe x).trans hx)
  let P : Sylow 2 G := Sylow.ofCard (centralizer ({x.val} : Set G)) (by rw [hc, hG]; decide +kernel)
  have hle : centralizer (D : Set G) ≤ P.toSubgroup :=
    centralizer_le (Set.singleton_subset_iff.mpr x.property)
  exact ⟨P, ha.trans hle, hb.trans hle⟩

theorem odd_fixed (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) (hd : Nat.card D ∣ 64) {q : ℕ} (ho : ¬ q ∣ 64)
    (g : normalizer (D : Set G)) (hg : orderOf g = q)
    (x : D) (he : D.normalizerMonoidHom g x = x) : x = 1 := by
  by_contra hx
  let U := zpowers (x : G)
  have hle : U ≤ D := zpowers_le.mpr x.property
  have heven : 2 ∣ Nat.card U := by
    have hd' := (card_dvd_of_le hle).trans hd
    have hn : Nat.card U ≠ 1 := by
      rw [Nat.card_zpowers, ne_eq, orderOf_eq_one_iff]
      exact fun h => hx (Subtype.ext h)
    exact (by decide +kernel : ∀ d ∈ (64 : ℕ).divisors, d ≠ 1 → 2 ∣ d) _
      (Nat.mem_divisors.mpr ⟨hd', by decide⟩) hn
  have hm : g.val ∈ centralizer (U : Set G) := by
    have hc : g.val * x.val * g.val⁻¹ = x.val := congrArg Subtype.val he
    have hcomm : Commute g.val x.val := mul_inv_eq_iff_eq_mul.mp hc
    apply mem_centralizer_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact (hcomm.symm.zpow_left i).eq
  obtain ⟨S, hs, _⟩ := common_sylow hG h U heven _ _ le_rfl le_rfl
  exact ho (((orderOf_coe g).trans hg).symm.dvd.trans
    ((S.toSubgroup.orderOf_dvd_natCard (hs hm)).trans (two_size hG S).dvd))

theorem odd_mod (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) (hd : Nat.card D ∣ 64) {q : ℕ} [Fact q.Prime] (ho : ¬ q ∣ 64)
    (hq : q ∣ Nat.card (normalizer (D : Set G))) : Nat.card D ≡ 1 [MOD q] := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (D : Set G)) q hq
  let U := zpowers g
  let := MulDistribMulAction.compHom D (D.normalizerMonoidHom.comp U.subtype)
  have hu : IsPGroup q U := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  have he : fixedPoints U D = {1} := by
    ext x
    refine ⟨fun hx => odd_fixed hG h D hd ho g hg x (hx (⟨g, mem_zpowers _⟩ : U)), ?_⟩
    rintro rfl a
    exact smul_one a
  have hm := hu.card_modEq_card_fixedPoints D
  rwa [he, Nat.card_coe_set_eq, Set.ncard_singleton] at hm

end Erdos1160.Order20160
