module

public import Erdos1160.Order1080SimpleIndex

import Erdos1160.External.Burnside.Burnside
import Erdos1160.FourSylowThree
import Erdos1160.OrderFiveHundredFortySylow
import Erdos1160.OrderOneHundredEightyNoFullFive
import Erdos1160.OrderThreeHundredSixtySimpleSylow
import all Erdos1160.Order720SimpleNormal
import Mathlib.GroupTheory.Transfer

/-!
# The degree-ten action at order 1080

With no nontrivial solvable normal subgroup, an order-1080 group is
simple or has a normal simple subgroup of order 360. In either case,
a subgroup of index ten has trivial core and is maximal.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem isSolvable_of_card_dvd_216 {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ∣ 216) : Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 2 ^ 3 * 3 ^ 3 from h)
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc
  obtain ⟨b, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact burnside_solvable he

private theorem dvd_216_of_dvd_1080 {n : ℕ} (hd : n ∣ 1080) (h5 : ¬ 5 ∣ n) : n ∣ 216 := by
  obtain ⟨c, d, hc, hd', rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show n ∣ 216 * 5 from hd)
  rcases (Nat.dvd_prime Nat.prime_five).mp hd' with rfl | rfl
  · simpa only [mul_one] using hc
  · exact (h5 (dvd_mul_left _ _)).elim

private theorem order1080_sylow_five_card {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 1080) (P : Sylow 5 G) :
    Nat.card P = 5 ∧ P.index = 216 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 216) hG (by decide)

private theorem order1080_radical_free_sylow_five_count {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1080)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 5 G) = 36 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  obtain ⟨hP, hPi⟩ := order1080_sylow_five_card hG P
  have hd : Nat.card (Sylow 5 G) ∣ 216 := hPi ▸ P.card_dvd_index
  have htest : ∀ d : Fin 217, (d : ℕ) ∣ 216 → (d : ℕ) ≡ 1 [MOD 5] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 36 ∨ (d : ℕ) = 216 := by decide +kernel
  have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨
      Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 216 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hc with hc | hc | hc | hc
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot := hrad P P.normal_of_subsingleton inferInstance
    rw [hbot, Subgroup.card_bot] at hP
    omega
  · let u := MulAction.toPermHom G (Sylow 5 G)
    have hKnd : ¬ 5 ∣ Nat.card u.ker := not_dvd_card_sylow_action_ker_of_card_eq_prime
      (fun Q => (order1080_sylow_five_card hG Q).1) (by rw [hc]; decide)
    have hK := hrad u.ker inferInstance (isSolvable_of_card_dvd_216
      (dvd_216_of_dvd_1080 (hG ▸ u.ker.card_subgroup_dvd_card) hKnd))
    have hcard := Subgroup.card_dvd_of_injective u ((u.ker_eq_bot_iff).mp hK)
    rw [Nat.card_perm, hc, hG] at hcard
    exact ((by decide : ¬ 1080 ∣ Nat.factorial 6) hcard).elim
  · exact hc
  · let H := normalizer (P : Set G)
    have hidx : H.index = 216 := P.card_eq_index_normalizer.symm.trans hc
    have hH := H.card_mul_index
    rw [hidx, hG] at hH
    have he : (P : Subgroup G) = H :=
      Subgroup.eq_of_le_of_card_ge P.le_normalizer (by rw [hP]; omega)
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hcentral : H ≤ centralizer (P : Set G) := by
      rw [← he]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let K := (MonoidHom.transferSylow P hcentral).ker
    have hcard : Nat.card K = 216 :=
      (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hPi
    have hK := hrad K inferInstance (isSolvable_of_card_dvd_216 (hcard ▸ dvd_rfl))
    rw [hK, Subgroup.card_bot] at hcard
    omega

private theorem order1080_sylow_five_le_of_normal_of_five_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 1080) (N : Subgroup G) [N.Normal]
    (h5 : 5 ∣ Nat.card N) (P : Sylow 5 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 5 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 5 * 5 ∣ 1080) (hm ▸ Nat.mul_dvd_mul h5 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hR : Nat.card R = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.prime_five.coprime_iff_not_dvd.mpr hQ)
      ((order1080_sylow_five_card hG P).1 ▸ (P : Subgroup G).card_map_dvd f)
      R.card_subgroup_dvd_card
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

private theorem order1080_proper_normal_card {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1080) (hS : Nat.card (Sylow 5 G) = 36)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hNt : N ≠ ⊤) : Nat.card N = 360 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hd : Nat.card N ∣ 1080 := hG ▸ N.card_subgroup_dvd_card
  have h5 : 5 ∣ Nat.card N := by
    by_contra h
    exact hN (hrad N inferInstance (isSolvable_of_card_dvd_216 (dvd_216_of_dvd_1080 hd h)))
  let P : Sylow 5 G := default
  have hle (P : Sylow 5 G) : (P : Subgroup G) ≤ N := order1080_sylow_five_le_of_normal_of_five_dvd hG N h5 P
  let Q := P.subtype (hle P)
  have hQ : Nat.card Q = 5 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle P)).toEquiv).trans (order1080_sylow_five_card hG P).1
  have hlow : 36 ≤ Nat.card (Sylow 5 N) := by
    rw [← hS]
    exact Nat.card_le_card_of_injective (fun T : Sylow 5 G => T.subtype (hle T))
      (fun _ _ => Sylow.subtype_injective)
  have hnd := Q.card_dvd_index
  have hcount := Nat.le_of_dvd (Nat.pos_of_ne_zero (Q : Subgroup N).index_ne_zero_of_finite) hnd
  have hlarge : 180 ≤ Nat.card N := by rw [← Q.card_mul_index, hQ]; omega
  have hsmall : Nat.card N ≤ 540 := by
    have hindex : 2 ≤ N.index := by
      have hn0 : N.index ≠ 0 := N.index_ne_zero_of_finite
      have hn1 : N.index ≠ 1 := fun h => hNt (Subgroup.index_eq_one.mp h)
      omega
    have hm := Nat.mul_le_mul_left (Nat.card N) hindex
    rw [N.card_mul_index, hG] at hm
    omega
  have ht : ∀ i : Fin 541, 180 ≤ i.val → i.val ∣ 1080 → 5 ∣ i.val →
      i.val = 180 ∨ i.val = 270 ∨ i.val = 360 ∨ i.val = 540 := by decide +kernel
  have hcases : Nat.card N = 180 ∨ Nat.card N = 270 ∨ Nat.card N = 360 ∨ Nat.card N = 540 :=
    ht ⟨_, Nat.lt_succ_of_le hsmall⟩ hlarge hd h5
  have hprod := Q.card_mul_index
  rw [hQ] at hprod
  rcases hcases with hc | hc | hc | hc
  · exact (card_sylow_five_ne_thirty_six_of_card_one_hundred_eighty hc (by omega)).elim
  · have hindex : (Q : Subgroup N).index = 54 := by omega
    have hd54 : Nat.card (Sylow 5 N) ∣ 54 := hindex ▸ hnd
    have hm := card_sylow_modEq_one 5 N
    have htest : ∀ i : Fin 55, 36 ≤ i.val → i.val ∣ 54 → i.val % 5 = 1 → False := by decide +kernel
    exact (htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd54)⟩ hlow hd54 hm).elim
  · exact hc
  · rcases order540_normal_five_or_nine hc with ⟨K, hKn, hK⟩ | ⟨K, hKn, hK⟩
    · let T : Sylow 5 N := Sylow.ofCard K (by rw [hK, hc]; decide +kernel)
      let : Unique (Sylow 5 N) := T.unique_of_normal hKn
      have h1 : Nat.card (Sylow 5 N) = 1 := Nat.card_unique
      omega
    · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let : K.Normal := hKn
      let T : Sylow 3 N := default
      let C := (T : Subgroup N).normalCore
      let : C.Characteristic := sylow_normalCore_characteristic T
      have hKp : IsPGroup 3 K := IsPGroup.of_card (n := 2) hK
      have hle : K ≤ C := Subgroup.normal_le_normalCore.mpr (hKp.le_sylow_of_normal T)
      have hmin := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)
      rw [hK] at hmin
      let : Group.IsNilpotent C := (T.isPGroup'.to_le (Subgroup.normalCore_le _)).isNilpotent
      let D := C.map N.subtype
      let e := C.equivMapOfInjective N.subtype N.subtype_injective
      let : Group.IsSolvable D := Group.isSolvable_of_isSolvable_injective
        (f := e.symm.toMonoidHom) e.symm.injective
      have hbot := hrad D inferInstance inferInstance
      have hcard : Nat.card D = Nat.card C := Subgroup.card_map_of_injective N.subtype_injective
      rw [hbot, Subgroup.card_bot] at hcard
      omega

private theorem order1080_index_ten_of_normal_360 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1080) (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hN : Nat.card N = 360) : ∃ H : Subgroup G, H.index = 10 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 N := default
  let R := (P : Subgroup N).map N.subtype
  let H := normalizer (R : Set G)
  have hRN : R ≤ N := Subgroup.map_subtype_le _
  have hR : R.subgroupOf N = (P : Subgroup N) :=
    Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
  have hHP : H.subgroupOf N = normalizer (P : Set N) := by
    change (normalizer (R : Set G)).subgroupOf N = _
    rw [Subgroup.subgroupOf_normalizer_eq hRN, hR, P.coe_coe]
  have hP : Nat.card (Sylow 3 N) = 10 := order_three_hundred_sixty_simple_card_sylow_three hN
  have hrel : H.relIndex N = 10 := by
    rw [Subgroup.relIndex, hHP, ← P.card_eq_index_normalizer, hP]
  have hNi : N.index = 3 := by rw [N.index_eq_card_div, hG, hN]
  have hsup : H ⊔ N = ⊤ := P.normalizer_sup_eq_top
  have hrel' : N.relIndex H = 3 := by
    rw [← Subgroup.relIndex_sup_right H N, hsup, Subgroup.relIndex_top_right, hNi]
  have hindex : (H ⊓ N).index = 30 := by rw [Subgroup.index_inf, hrel, hNi]
  rw [inf_comm, Subgroup.index_inf, hrel'] at hindex
  exact ⟨H, by omega⟩

private theorem order1080_no_index_two_or_five {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1080) (hS : Nat.card (Sylow 5 G) = 36)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (H : Subgroup G) : ¬ (H.index = 2 ∨ H.index = 5) := by
  intro hi
  have hHt : H ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hi
    omega
  let K := H.normalCore
  have hKtop : K ≠ ⊤ := fun h => hHt (top_le_iff.mp (h ▸ H.normalCore_le))
  by_cases hb : K = ⊥
  · have hf := card_core_quotient_dvd_factorial H
    change Nat.card (G ⧸ K) ∣ H.index.factorial at hf
    rw [← K.index_eq_card, hb, Subgroup.index_bot, hG] at hf
    exact (by decide : ¬ 1080 ∣ Nat.factorial 5)
      (hf.trans (Nat.factorial_dvd_factorial (by omega : H.index ≤ 5)))
  · have hK := order1080_proper_normal_card hG hS hrad K hb hKtop
    have hKi : K.index = 3 := by rw [K.index_eq_card_div, hG, hK]
    have hd := Subgroup.index_dvd_of_le H.normalCore_le
    change H.index ∣ K.index at hd
    rw [hKi] at hd
    rcases hi with hi | hi
    · exact (by decide : ¬ 2 ∣ 3) (hi ▸ hd)
    · exact (by decide : ¬ 5 ∣ 3) (hi ▸ hd)

/-- A group of order 1080 with trivial solvable radical has a core-free
maximal subgroup of index ten. -/
theorem order1080_radical_free_degree_ten {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1080)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    ∃ H : Subgroup G, H.index = 10 ∧ H.normalCore = ⊥ ∧ IsCoatom H := by
  let hS := order1080_radical_free_sylow_five_count hG hrad
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, H.index = 10 := by
    by_cases hs : IsSimpleGroup G
    · let : IsSimpleGroup G := hs
      exact order1080_simple_exists_index_ten hG
    · let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
      have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! hc
        exact hs ⟨fun N hn => or_iff_not_imp_left.mpr (hc N hn)⟩
      obtain ⟨N, hn, hb, ht⟩ := hex
      let : N.Normal := hn
      have hN := order1080_proper_normal_card hG hS hrad N hb ht
      let : IsSimpleGroup N := order720_normal_360_isSimpleGroup hrad N hN
      exact order1080_index_ten_of_normal_360 hG N hN
  have hHt : H ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hH
    omega
  have hHc : Nat.card H = 108 := by
    have h := H.card_mul_index
    rw [hH, hG] at h
    omega
  have hcore : H.normalCore = ⊥ := by
    by_contra hn
    have htop : H.normalCore ≠ ⊤ := fun h => hHt (top_le_iff.mp (h ▸ H.normalCore_le))
    have hK := order1080_proper_normal_card hG hS hrad H.normalCore hn htop
    have hle := Subgroup.card_le_of_le H.normalCore_le
    rw [hK, hHc] at hle
    omega
  refine ⟨H, hH, hcore, hHt, fun K hHK => ?_⟩
  have hd : K.index ∣ 10 := hH ▸ Subgroup.index_dvd_of_le hHK.le
  have htest : ∀ d : Fin 11, (d : ℕ) ∣ 10 →
      (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 5 ∨ (d : ℕ) = 10 := by decide +kernel
  have hc : K.index = 1 ∨ K.index = 2 ∨ K.index = 5 ∨ K.index = 10 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
  rcases hc with hi | hi | hi | hi
  · exact Subgroup.index_eq_one.mp hi
  · exact (order1080_no_index_two_or_five hG hS hrad K (Or.inl hi)).elim
  · exact (order1080_no_index_two_or_five hG hS hrad K (Or.inr hi)).elim
  · have hp := K.card_mul_index
    rw [hi, hG] at hp
    have hlt := Subgroup.card_lt_of_lt hHK
    rw [hHc] at hlt
    omega

end Erdos1160

/-- info: 'Erdos1160.order1080_radical_free_degree_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1080_radical_free_degree_ten
