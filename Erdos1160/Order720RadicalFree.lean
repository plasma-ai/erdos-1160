module

public import Erdos1160.OrderThreeHundredSixtyRadicalFree

import Erdos1160.FourSylowThree
import Erdos1160.NineSolvable
import Erdos1160.OrderOneHundredEightyNoFullFive
import all Erdos1160.OrderThreeHundredSixtySolvableNormal
import Erdos1160.PrimeOddPartSolvable
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow-five reduction at order 720
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The four possible numbers of Sylow five subgroups at order 720. -/
theorem order720_sylow_five_cases {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 720) :
    Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨
      Nat.card (Sylow 5 G) = 16 ∨ Nat.card (Sylow 5 G) = 36 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 144 := hP.2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have hc : ∀ d : Fin 145, d.val ∣ 144 → d.val % 5 = 1 →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 16 ∨ d.val = 36 := by decide +kernel
  exact hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm

private theorem isSolvable_of_card_dvd_one_hundred_forty_four {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ∣ 144) : Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 2 ^ 4 * 3 ^ 2 from h)
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  interval_cases b
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card (by simpa only [pow_zero, mul_one] using he) :
      IsPGroup 2 G).isNilpotent
    infer_instance
  · exact isSolvable_of_card_two_pow_mul_of_small_odd_prime (p := 3) (Or.inl rfl)
      (by simpa only [pow_one] using he)
  · exact isSolvable_of_card_two_pow_mul_nine he

private theorem dvd_one_hundred_forty_four_of_dvd_seven_hundred_twenty {n : ℕ}
    (hd : n ∣ 720) (h5 : ¬ 5 ∣ n) : n ∣ 144 := by
  obtain ⟨c, d, hc, hd', rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show n ∣ 144 * 5 from hd)
  rcases (Nat.dvd_prime Nat.prime_five).mp hd' with rfl | rfl
  · simpa only [mul_one] using hc
  · exact (h5 (dvd_mul_left _ _)).elim

private theorem order720_sylow_five_le_of_normal_of_five_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 720) (N : Subgroup G) [N.Normal]
    (h5 : 5 ∣ Nat.card N) (P : Sylow 5 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 5 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 5 * 5 ∣ 720) (hm ▸ Nat.mul_dvd_mul h5 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hR : Nat.card R = 1 := by
    obtain ⟨b, hb⟩ := (P.isPGroup'.map f).exists_card_eq
    change Nat.card R = 5 ^ b at hb
    cases b with
    | zero => simpa only [pow_zero] using hb
    | succ b => exact (hQ ((dvd_pow_self 5 (Nat.succ_ne_zero b)).trans
        (hb ▸ R.card_subgroup_dvd_card))).elim
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

private theorem order720_normal_complement_of_sixteen_sylow_five
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 720)
    (hS : Nat.card (Sylow 5 G) = 16) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 144 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 144) hG (by decide)
  let : IsCyclic P := isCyclic_of_prime_card hP
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 45 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hS, hG] at h
    omega
  let a := (P : Subgroup G).normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hcentral : N ≤ centralizer (P : Set G) := by
    intro x hx
    let y : N := ⟨x, hx⟩
    have h45 := (orderOf_map_dvd a y).trans (orderOf_dvd_natCard y)
    have h4 := orderOf_dvd_natCard (a y)
    rw [hN] at h45
    rw [hAut] at h4
    have hy : y ∈ a.ker := MonoidHom.mem_ker.mpr
      (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h45 h4)))
    rw [show a.ker = _ from Subgroup.normalizerMonoidHom_ker (P : Subgroup G)] at hy
    exact hy
  let K := (MonoidHom.transferSylow P hcentral).ker
  have hK : Nat.card K = 144 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hPi
  exact ⟨K, inferInstance, hK⟩

private theorem order720_perm_six_of_six_sylow_five
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 720)
    (hS : Nat.card (Sylow 5 G) = 6)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nonempty (G ≃* Perm (Fin 6)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let u := MulAction.toPermHom G (Sylow 5 G)
  have hKnd : ¬ 5 ∣ Nat.card u.ker := not_dvd_card_sylow_action_ker_of_card_eq_prime
    (fun Q => (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 144) hG (by decide)).1)
    (by rw [hS]; decide)
  have hK := hrad u.ker inferInstance
    (isSolvable_of_card_dvd_one_hundred_forty_four
      (dvd_one_hundred_forty_four_of_dvd_seven_hundred_twenty (hG ▸ u.ker.card_subgroup_dvd_card) hKnd))
  let e := (Finite.equivFin (Sylow 5 G)).trans (finCongr hS)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.permCongrHom.injective.comp ((u.ker_eq_bot_iff).mp hK)
  have hS6 : Nat.card (Perm (Fin 6)) = 720 := by rw [Nat.card_perm, Nat.card_fin]; decide
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf, hG.trans hS6.symm⟩)⟩

private theorem order720_proper_normal_of_thirty_six_sylow_five
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 720)
    (hS : Nat.card (Sylow 5 G) = 36)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hNt : N ≠ ⊤) : Nat.card N = 360 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hd : Nat.card N ∣ 720 := hG ▸ N.card_subgroup_dvd_card
  have h5 : 5 ∣ Nat.card N := by
    by_contra h
    exact hN (hrad N inferInstance (isSolvable_of_card_dvd_one_hundred_forty_four
      (dvd_one_hundred_forty_four_of_dvd_seven_hundred_twenty hd h)))
  let P : Sylow 5 G := default
  have hle (P : Sylow 5 G) : (P : Subgroup G) ≤ N :=
    order720_sylow_five_le_of_normal_of_five_dvd hG N h5 P
  let Q := P.subtype (hle P)
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
  have hQ : Nat.card Q = 5 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle P)).toEquiv).trans hP
  have hlow : 36 ≤ Nat.card (Sylow 5 N) := by
    rw [← hS]
    exact Nat.card_le_card_of_injective (fun T : Sylow 5 G => T.subtype (hle T))
      (fun _ _ => Sylow.subtype_injective)
  have hnd := Q.card_dvd_index
  have hcount := Nat.le_of_dvd (Nat.pos_of_ne_zero (Q : Subgroup N).index_ne_zero_of_finite) hnd
  have hlarge : 180 ≤ Nat.card N := by rw [← Q.card_mul_index, hQ]; omega
  have hsmall : Nat.card N ≤ 360 := by
    have hindex : 2 ≤ N.index := by
      have hn0 : N.index ≠ 0 := N.index_ne_zero_of_finite
      have hn1 : N.index ≠ 1 := fun h => hNt (Subgroup.index_eq_one.mp h)
      omega
    have hm := Nat.mul_le_mul_left (Nat.card N) hindex
    rw [N.card_mul_index, hG] at hm
    omega
  have ht : ∀ i : Fin 361, 180 ≤ i.val → i.val ∣ 720 → 5 ∣ i.val →
      i.val = 180 ∨ i.val = 240 ∨ i.val = 360 := by decide +kernel
  have hprod := Q.card_mul_index
  rw [hQ] at hprod
  rcases ht ⟨_, Nat.lt_succ_of_le hsmall⟩ hlarge hd h5 with hc | hc | hc
  · change Nat.card N = 180 at hc
    exact (card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty hc (by omega)).elim
  · change Nat.card N = 240 at hc
    have hindex : (Q : Subgroup N).index = 48 := by omega
    have hd48 : Nat.card (Sylow 5 N) ∣ 48 := hindex ▸ hnd
    have hm := card_sylow_modEq_one 5 N
    have htest : ∀ i : Fin 49, 36 ≤ i.val → i.val ∣ 48 → i.val % 5 = 1 → False := by
      decide +kernel
    exact (htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd48)⟩ hlow hd48 hm).elim
  · exact hc

/-- Without a nontrivial solvable normal subgroup, a group of order 720
is symmetric on six points, is simple, or has a normal subgroup of order 360. -/
theorem order720_radical_free_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 720)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nonempty (G ≃* Perm (Fin 6)) ∨ IsSimpleGroup G ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 360 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases order720_sylow_five_cases hG with h | h | h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let P : Sylow 5 G := default
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hP : Nat.card P = 5 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
    have hbot := hrad P P.normal_of_subsingleton inferInstance
    rw [hbot, Subgroup.card_bot] at hP
    contradiction
  · exact Or.inl (order720_perm_six_of_six_sylow_five hG h hrad)
  · obtain ⟨N, hn, hc⟩ := order720_normal_complement_of_sixteen_sylow_five hG h
    have hb := hrad N hn (isSolvable_of_card_dvd_one_hundred_forty_four (hc ▸ dvd_rfl))
    rw [hb, Subgroup.card_bot] at hc
    contradiction
  · by_cases hs : IsSimpleGroup G
    · exact Or.inr (Or.inl hs)
    · apply Or.inr
      apply Or.inr
      let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
      have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! hc
        exact hs ⟨fun N hn => or_iff_not_imp_left.mpr (hc N hn)⟩
      obtain ⟨N, hn, hb, ht⟩ := hex
      let : N.Normal := hn
      exact ⟨N, hn, order720_proper_normal_of_thirty_six_sylow_five hG h hrad N hb ht⟩

end Erdos1160

/-- info: 'Erdos1160.order720_radical_free_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order720_radical_free_cases
