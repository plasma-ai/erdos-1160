module

public import Erdos1160.Order1560ElementCount
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.Transfer

/-!
# The Sylow three count excludes simple groups of order 1560

Transfer gives each Sylow three centralizer order six. This rules out a
Sylow five normalizer containing an element of order three. The remaining
Sylow counts exceed the group order.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem order1560_centralizer_sylow_three_card {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 1560)
    (h3 : Nat.card (Sylow 3 G) = 130) (P : Sylow 3 G) :
    Nat.card (centralizer (P : Set G)) = 6 := by
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 520) hG (by decide)
  have hN : Nat.card N = 12 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, h3, hG] at h
    omega
  let : IsCyclic P := isCyclic_of_prime_card hP
  let f := (P : Subgroup G).normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = 2 := by
    rw [IsCyclic.card_mulAut, hP, pow_one, Nat.totient_prime Nat.prime_three]
  have hker : f.ker = C.subgroupOf N := Subgroup.normalizerMonoidHom_ker _
  have hdiv : Nat.card f.range ∣ 2 := hAut ▸ f.range.card_subgroup_dvd_card
  have hR : Nat.card f.range = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exfalso
      have htop : f.ker = ⊤ := Subgroup.index_eq_one.mp ((Subgroup.index_ker f).trans h)
      have hNC : N ≤ C := by
        intro x hx
        have hxk : (⟨x, hx⟩ : N) ∈ f.ker := htop.symm ▸ Subgroup.mem_top _
        rw [hker] at hxk
        exact hxk
      let K := (MonoidHom.transferSylow P hNC).ker
      have hK : Nat.card K = 520 :=
        (MonoidHom.ker_transferSylow_isComplement' P hNC).index_eq_card.symm.trans hi
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hKbot | hKtop
      · rw [hKbot, Subgroup.card_bot] at hK
        contradiction
      · rw [hKtop, Subgroup.card_top, hG] at hK
        contradiction
    · exact h
  have hkerCard : Nat.card f.ker = Nat.card C := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer _)).toEquiv
  have hm := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card N at hm
  rw [hkerCard, hR, hN] at hm
  change Nat.card C = 6
  omega

private theorem order1560_sylow_five_count_of_sylow_three_count {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1560) (h3 : Nat.card (Sylow 3 G) = 130) :
    Nat.card (Sylow 5 G) = 156 := by
  classical
  let P : Sylow 5 G := default
  obtain ⟨hP, hi⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 312) hG (by decide)
  let N := normalizer (P : Set G)
  have hd : Nat.card (Sylow 5 G) ∣ 312 := hi ▸ P.card_dvd_index
  have hcases : ∀ d : Fin 313, d.val ∣ 312 → d.val ≡ 1 [MOD 5] →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 26 ∨ d.val = 156 := by decide +kernel
  have hcount : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨
      Nat.card (Sylow 5 G) = 26 ∨ Nat.card (Sylow 5 G) = 156 :=
    hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hcount with h | h | h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hP
      contradiction
    · rw [htop, Subgroup.card_top, hG] at hP
      contradiction
  · exfalso
    have hiN : N.index = 6 := P.card_eq_index_normalizer.symm.trans h
    have hcore : N.normalCore = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal N.normalCore).resolve_right fun htop => by
        have hN : N = ⊤ := top_unique (htop ▸ N.normalCore_le)
        rw [hN, Subgroup.index_top] at hiN
        exact (by decide : (1 : ℕ) ≠ 6) hiN
    have hdiv := card_core_quotient_dvd_factorial N
    rw [← N.normalCore.index_eq_card, hcore, Subgroup.index_bot, hG, hiN] at hdiv
    exact (by decide : ¬ 1560 ∣ Nat.factorial 6) hdiv
  · exfalso
    have hN : Nat.card N = 60 := by
      have hm := N.card_mul_index
      rw [← P.card_eq_index_normalizer, h, hG] at hm
      omega
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (hN.symm ▸ (by decide : 3 ∣ 60))
    let : IsCyclic P := isCyclic_of_prime_card hP
    let f := (P : Subgroup G).normalizerMonoidHom
    have hAut : Nat.card (MulAut P) = 4 := by
      rw [IsCyclic.card_mulAut, hP, pow_one, Nat.totient_prime Nat.prime_five]
    have hd3 : orderOf (f z) ∣ 3 := hz ▸ orderOf_map_dvd f z
    have hd4 : orderOf (f z) ∣ 4 := hAut ▸ orderOf_dvd_natCard (f z)
    have hzC : (z : G) ∈ centralizer (P : Set G) := by
      have hker : z ∈ f.ker := MonoidHom.mem_ker.mpr
        (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) hd3 hd4))
      change z ∈ (P : Subgroup G).normalizerMonoidHom.ker at hker
      rwa [Subgroup.normalizerMonoidHom_ker] at hker
    have hzo : orderOf (z : G) = 3 := (Subgroup.orderOf_coe z).trans hz
    let Q : Sylow 3 G := Sylow.ofCard (Subgroup.zpowers (z : G)) (by
      rw [Nat.card_zpowers, hzo, hG]
      decide +kernel)
    have hPC : (P : Subgroup G) ≤ centralizer (Q : Set G) := by
      change (P : Subgroup G) ≤ centralizer (Subgroup.zpowers (z : G) : Set G)
      rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
      intro x hx
      exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hzC x hx)
    have hP5 : Nat.card P = 5 := hP
    have hdiv : 5 ∣ Nat.card (centralizer (Q : Set G)) := hP5 ▸ Subgroup.card_dvd_of_le hPC
    rw [order1560_centralizer_sylow_three_card hG h3 Q] at hdiv
    exact (by decide : ¬ 5 ∣ 6) hdiv
  · exact h

/-- The order-1560 Sylow three and thirteen counts contradict simplicity. -/
theorem false_of_simple_order1560_of_sylow_three_count {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1560) (h3 : Nat.card (Sylow 3 G) = 130)
    (h13 : Nat.card (Sylow 13 G) = 40) : False := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h5 := order1560_sylow_five_count_of_sylow_three_count hG h3
  apply false_of_order1560_sylow_counts hG h3 h5 h13
  intro P
  let C := centralizer (P : Set G)
  have hC : Nat.card C = 6 := order1560_centralizer_sylow_three_card hG h3 P
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (hC.symm ▸ (by decide : 2 ∣ 6))
  exact ⟨(t : G), (Subgroup.orderOf_coe t).trans ht, t.property⟩

end Erdos1160

/-- info: 'Erdos1160.false_of_simple_order1560_of_sylow_three_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_simple_order1560_of_sylow_three_count
