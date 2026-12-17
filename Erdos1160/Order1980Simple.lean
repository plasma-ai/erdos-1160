module

public import Erdos1160.Order1980SylowEleven

import Erdos1160.Order1980InvolutionIncidence
import Erdos1160.SylowCore
import Erdos1160.SylowFourInvolutionFusion
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Transfer

/-!
# No simple group of order 1980

The local involution counts come from the order-44 Sylow eleven
normalizer and its order-22 centralizer. An involution swaps an odd
number of pairs in the conjugation action on the Sylow eleven set.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem noncentral_sylow_normalizer_of_simple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : 1 < Nat.card P) (hi : 1 < P.index) :
    ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  intro hc
  let K := (MonoidHom.transferSylow P hc).ker
  have hK : Nat.card K = P.index :=
    (MonoidHom.ker_transferSylow_isComplement' P hc).index_eq_card.symm
  rcases Subgroup.Normal.eq_bot_or_eq_top K with h | h
  · rw [h, Subgroup.card_bot] at hK
    omega
  · rw [h, Subgroup.card_top] at hK
    have hl := Nat.mul_lt_mul_of_pos_right hP (by omega : 0 < P.index)
    rw [one_mul, P.card_mul_index, hK] at hl
    exact (lt_irrefl _ hl)

private theorem simple_order1980_no_order_four {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 2)] (hG : Nat.card G = 1980) (x : G) :
    orderOf x ≠ 4 := by
  intro hx
  let P : Sylow 2 G := Sylow.ofCard (zpowers x) (by rw [Nat.card_zpowers, hx, hG]; decide +kernel)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 495) hG (by decide)
  have hcyc : IsCyclic P := isCyclic_zpowers x
  have hcent := hcyc.normalizer_le_centralizer (by rw [hG]; decide)
  exact noncentral_sylow_normalizer_of_simple P (by omega) (by omega) hcent

private theorem simple_order1980_radical_free {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980) :
    ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥ := by
  let P : Sylow 11 G := default
  have hP := (order1980_sylow_eleven_card_index hG P).1
  have hnon : ¬ Group.IsSolvable G := by
    intro hsolv
    let : Group.IsSolvable G := hsolv
    have hbot := (Subgroup.Normal.eq_bot_or_eq_top (commutator G)).resolve_right
      (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    let : IsMulCommutative G := (commutator_eq_bot_iff G).mp hbot
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup G) with h | h
    · rw [h, Subgroup.card_bot] at hP
      omega
    · rw [h, Subgroup.card_top, hG] at hP
      omega
  intro N hn hsolv
  let : N.Normal := hn
  apply (Subgroup.Normal.eq_bot_or_eq_top N).resolve_right
  intro htop
  let : Group.IsSolvable (⊤ : Subgroup G) := htop ▸ hsolv
  exact hnon (Group.isSolvable_of_isSolvable_injective
    (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom) Subgroup.topEquiv.symm.injective)

private theorem card_order_two_elements_of_commutative_order_22 {C : Type*} [Group C] [Finite C]
    [IsMulCommutative C] [Fact (Nat.Prime 2)] (hC : Nat.card C = 22) :
    Nat.card {x : C // orderOf x = 2} = 1 := by
  let T : Sylow 2 C := default
  have hT : Nat.card T = 2 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 11) hC (by decide)).1
  obtain ⟨t, ht, htAll⟩ := (Nat.card_eq_two_iff' (1 : T)).mp hT
  have htSq : t ^ 2 = 1 := by
    have htPow : t ^ Nat.card (T : Subgroup C) = 1 := pow_card_eq_one'
    change Nat.card (T : Subgroup C) = 2 at hT
    rwa [hT] at htPow
  have ht2 : orderOf (t : C) = 2 := (Subgroup.orderOf_coe t).trans (orderOf_eq_prime htSq ht)
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩, ⟨⟨t, ht2⟩⟩⟩
  have huni (x : C) (hx : orderOf x = 2) : x = (t : C) := by
    have hxP : IsPGroup 2 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    have hxT : x ∈ (T : Subgroup C) := hxP.le_sylow_of_normal T (mem_zpowers x)
    have hxne : (⟨x, hxT⟩ : T) ≠ 1 := by
      intro h
      have h1 : x = 1 := congrArg Subtype.val h
      simp [h1] at hx
    exact congrArg Subtype.val (htAll _ hxne)
  exact Subtype.ext ((huni x x.property).trans (huni y y.property).symm)

private theorem simple_order1980_local_involution_counts {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 2)] [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980)
    (hs : Nat.card (Sylow 11 G) = 45) (P : Sylow 11 G) :
    Nat.card {t : G // orderOf t = 2 ∧ t ∈ centralizer (P : Set G)} = 1 ∧
    Nat.card {t : G // orderOf t = 2 ∧ t ∈ normalizer (P : Set G)} = 23 := by
  classical
  let H := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hCH : C ≤ H := centralizer_le_normalizer _
  have hH : Nat.card H = 44 := order1980_sylow_eleven_normalizer_card hG hs P
  obtain ⟨hP, hi⟩ := order1980_sylow_eleven_card_index hG P
  let : IsCyclic P := isCyclic_of_prime_card hP
  let f := (P : Subgroup G).normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = 10 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hdiv : Nat.card f.range ∣ 2 :=
    Nat.dvd_gcd (hH ▸ Subgroup.card_range_dvd f) (hAut ▸ f.range.card_subgroup_dvd_card)
  have hf2 : Nat.card f.range = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exfalso
      apply noncentral_sylow_normalizer_of_simple P (by omega) (by omega)
      intro x hx
      have hf : f.ker = ⊤ := Subgroup.index_eq_one.mp ((Subgroup.index_ker f).trans h)
      have hxk : (⟨x, hx⟩ : H) ∈ f.ker := hf.symm ▸ Subgroup.mem_top _
      change (⟨x, hx⟩ : H) ∈ (P : Subgroup G).normalizerMonoidHom.ker at hxk
      rw [Subgroup.normalizerMonoidHom_ker] at hxk
      exact hxk
    · exact h
  have hfker : f.ker = C.subgroupOf H := Subgroup.normalizerMonoidHom_ker _
  have hkerCard : Nat.card f.ker = Nat.card C := by
    rw [hfker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCH).toEquiv
  have hC : Nat.card C = 22 := by
    have hm := Subgroup.card_ker_mul_card_range f
    change Nat.card f.ker * Nat.card f.range = Nat.card H at hm
    rw [hkerCard, hf2, hH] at hm
    omega
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer (H := (P : Subgroup G))
  let D := (P : Subgroup G).subgroupOf C
  have hD : Nat.card D = 11 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have hDC : D ≤ center C := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp y.property x hx).symm
  let : D.Normal := D.normal_of_le_center hDC
  have hCQ : Nat.card (C ⧸ D) = 2 := by
    rw [← D.index_eq_card, D.index_eq_card_div, hC, hD]
  let : IsCyclic (C ⧸ D) := isCyclic_of_prime_card hCQ
  let : IsMulCommutative C := (QuotientGroup.mk' D).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [QuotientGroup.ker_mk']; exact hDC)
  let A : Set G := {t : G | orderOf t = 2 ∧ t ∈ C}
  let B : Set G := (H : Set G) \ (C : Set G)
  have hA : Nat.card A = 1 := by
    let e : {x : C // orderOf x = 2} ≃ A :=
      { toFun := fun x => ⟨x.val, (Subgroup.orderOf_coe x.val).trans x.property, x.val.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.2⟩, (Subgroup.orderOf_coe _).symm.trans x.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).symm.trans (card_order_two_elements_of_commutative_order_22 hC)
  refine ⟨hA, ?_⟩
  let S := (P : Subgroup G).subgroupOf H
  let : S.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer
    ((P : Subgroup G).le_normalizer)).mpr le_rfl
  have hS : Nat.card S = 11 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (P : Subgroup G).le_normalizer).toEquiv).trans hP
  have hHQ : Nat.card (H ⧸ S) = 4 := by
    rw [← S.index_eq_card, S.index_eq_card_div, hH, hS]
  have hBout (x : G) (hx : x ∈ B) : orderOf x = 2 := by
    let y : H := ⟨x, hx.1⟩
    have hy4 : y ^ 4 ∈ S := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' S (y ^ 4) = 1
      rw [map_pow]
      simpa only [hHQ] using pow_card_eq_one' (x := QuotientGroup.mk' S y)
    have hxP : x ^ 4 ∈ (P : Subgroup G) := hy4
    have hpow : x ^ 4 = 1 := by
      by_contra hne
      let z : P := ⟨x ^ 4, hxP⟩
      have hz : z ≠ 1 := fun h => hne (congrArg Subtype.val h)
      have hzEleven : z ^ 11 = 1 := by
        have hzPow : z ^ Nat.card (P : Subgroup G) = 1 := pow_card_eq_one'
        change Nat.card (P : Subgroup G) = 11 at hP
        rwa [hP] at hzPow
      have hzOrder : orderOf z = 11 := orderOf_eq_prime hzEleven hz
      have hzTop : zpowers z = ⊤ := (zpowers z).eq_top_of_card_eq
        ((Nat.card_zpowers z).trans (hzOrder.trans hP.symm))
      have hfix : f y z = z := by
        apply Subtype.ext
        change x * x ^ 4 * x⁻¹ = x ^ 4
        rw [((Commute.refl x).pow_right 4).eq, mul_inv_cancel_right]
      have hfy : f y = 1 := by
        apply MulEquiv.ext
        intro w
        have hw : w ∈ zpowers z := hzTop.symm ▸ Subgroup.mem_top _
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hw
        change f y w = w
        rw [← hn, map_zpow, hfix]
      have hyker : y ∈ f.ker := MonoidHom.mem_ker.mpr hfy
      rw [hfker] at hyker
      exact hx.2 hyker
    have hd : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hcases : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by decide +kernel
    rcases hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd with h | h | h
    · exact (hx.2 ((orderOf_eq_one_iff.mp h).symm ▸ C.one_mem)).elim
    · exact h
    · exact (simple_order1980_no_order_four hG x h).elim
  have hB : B.ncard = 22 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (show (C : Set G) ⊆ H from hCH)
    change B.ncard + (C : Set G).ncard = (H : Set G).ncard at h
    rw [← Nat.card_coe_set_eq (C : Set G), ← Nat.card_coe_set_eq (H : Set G)] at h
    change B.ncard + Nat.card C = Nat.card H at h
    rw [hC, hH] at h
    omega
  have hU : {x : G | orderOf x = 2 ∧ x ∈ H} = A ∪ B := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hx, hxC⟩
      · exact Or.inr ⟨hxH, hxC⟩
    · rintro (⟨hx, hxC⟩ | hxB)
      · exact ⟨hx, hCH hxC⟩
      · exact ⟨hBout x hxB, hxB.1⟩
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  have hAn : A.ncard = 1 := (Nat.card_coe_set_eq A).symm.trans hA
  change Nat.card ({x : G | orderOf x = 2 ∧ x ∈ H} : Set G) = 23
  rw [hU, Nat.card_coe_set_eq, Set.ncard_union_eq hd, hAn, hB]

/-- There is no simple group of order 1980. -/
theorem order1980_not_simple {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1980) : ¬ IsSimpleGroup G := by
  intro hS
  let : IsSimpleGroup G := hS
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hs := order1980_radical_free_sylow_eleven_count hG (simple_order1980_radical_free hG)
  let Q : Sylow 2 G := default
  obtain ⟨hQ, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 495) hG (by decide)
  have hnc := noncentral_sylow_normalizer_of_simple Q (by omega) (by omega)
  have hconj (x y : G) (hx : orderOf x = 2) (hy : orderOf y = 2) : IsConj x y :=
    isConj_of_orderOf_eq_two_of_noncentral_sylow_four Q hQ hnc hx hy
  exact order1980_simple_false_of_involution_counts hG hs hconj
    (fun P => (simple_order1980_local_involution_counts hG hs P).1)
    (fun P => (simple_order1980_local_involution_counts hG hs P).2)

end Erdos1160

/-- info: 'Erdos1160.order1980_not_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1980_not_simple
