module

public import Erdos1160.SylowCore
import all Erdos1160.Order1080SimpleIndex
import all Erdos1160.OrderThreeHundredTwentyCentralizer
import Erdos1160.External.Burnside.Burnside
import Mathlib.GroupTheory.Transfer
import Erdos1160.FourSylowThree
import Erdos1160.Order1080RadicalFree
import Erdos1160.Order720RadicalFree

/-! # Sylow actions at order 2160 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem isSolvable_of_card_dvd_432 {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ∣ 432) : Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 2 ^ 4 * 3 ^ 3 from h)
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc
  obtain ⟨b, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact burnside_solvable he

private theorem dvd_432_of_dvd_2160 {n : ℕ} (hd : n ∣ 2160) (h5 : ¬ 5 ∣ n) : n ∣ 432 := by
  obtain ⟨c, d, hc, hd', rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show n ∣ 432 * 5 from hd)
  rcases (Nat.dvd_prime Nat.prime_five).mp hd' with rfl | rfl
  · simpa only [mul_one] using hc
  · exact (h5 (dvd_mul_left _ _)).elim

private theorem order2160_sylow_five_card {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 2160) (P : Sylow 5 G) :
    Nat.card P = 5 ∧ P.index = 432 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 432) hG (by decide)

private theorem order2160_normal_complement_of_sixteen_sylow_five
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 2160)
    (hS : Nat.card (Sylow 5 G) = 16) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 432 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 432) hG (by decide)
  let : IsCyclic P := isCyclic_of_prime_card hP
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 135 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hS, hG] at h
    omega
  let a := (P : Subgroup G).normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hcentral : N ≤ centralizer (P : Set G) := by
    intro x hx
    let y : N := ⟨x, hx⟩
    have h135 := (orderOf_map_dvd a y).trans (orderOf_dvd_natCard y)
    have h4 := orderOf_dvd_natCard (a y)
    rw [hN] at h135
    rw [hAut] at h4
    have hy : y ∈ a.ker := MonoidHom.mem_ker.mpr
      (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h135 h4)))
    rw [show a.ker = _ from Subgroup.normalizerMonoidHom_ker (P : Subgroup G)] at hy
    exact hy
  let K := (MonoidHom.transferSylow P hcentral).ker
  have hK : Nat.card K = 432 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hPi
  exact ⟨K, inferInstance, hK⟩

theorem order2160_radical_free_sylow_five_count {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2160)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 216 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  obtain ⟨hP, hPi⟩ := order2160_sylow_five_card hG P
  have hd : Nat.card (Sylow 5 G) ∣ 432 := hPi ▸ P.card_dvd_index
  have htest : ∀ d : Fin 433, (d : ℕ) ∣ 432 → (d : ℕ) ≡ 1 [MOD 5] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 16 ∨ (d : ℕ) = 36 ∨ (d : ℕ) = 216 := by decide +kernel
  have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 16 ∨
      Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 216 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hc with hc | hc | hc | hc | hc
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot := hrad P P.normal_of_subsingleton inferInstance
    rw [hbot, Subgroup.card_bot] at hP
    omega
  · let u := MulAction.toPermHom G (Sylow 5 G)
    have hKnd : ¬ 5 ∣ Nat.card u.ker := not_dvd_card_sylow_action_ker_of_card_eq_prime
      (fun Q => (order2160_sylow_five_card hG Q).1) (by rw [hc]; decide)
    have hK := hrad u.ker inferInstance (isSolvable_of_card_dvd_432
      (dvd_432_of_dvd_2160 (hG ▸ u.ker.card_subgroup_dvd_card) hKnd))
    have hcard := Subgroup.card_dvd_of_injective u ((u.ker_eq_bot_iff).mp hK)
    rw [Nat.card_perm, hc, hG] at hcard
    exact ((by decide : ¬ 2160 ∣ Nat.factorial 6) hcard).elim
  · obtain ⟨K, hKn, hK⟩ := order2160_normal_complement_of_sixteen_sylow_five hG hc
    have hb := hrad K hKn (isSolvable_of_card_dvd_432 (hK ▸ dvd_rfl))
    rw [hb, Subgroup.card_bot] at hK
    omega
  · exact Or.inl hc
  · exact Or.inr hc

private theorem order2160_no_five_action {T : Type*} [Group T] [Finite T]
    (hT : Nat.card T = 9 ∨ Nat.card T = 27) (a : MulAut T) (ha : orderOf a ∣ 5) : a = 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases (Nat.dvd_prime Nat.prime_five).mp ha with h | h
  · exact orderOf_eq_one_iff.mp h
  let F := orderFiveFixedSubgroup a
  have hA : IsPGroup 5 (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])
  have hm := hA.card_modEq_card_fixedPoints T
  change Nat.card T % 5 = Nat.card F % 5 at hm
  have hd := F.card_subgroup_dvd_card
  have ht := F.card_le_card_group
  have hc : Nat.card F = Nat.card T := by
    have htest : ∀ t : Fin 28, ∀ f : Fin 28, (t.val = 9 ∨ t.val = 27) →
        f.val ∣ t.val → t.val % 5 = f.val % 5 → f.val = t.val := by decide +kernel
    have ht' : Nat.card T < 28 := by rcases hT with h | h <;> rw [h] <;> decide
    exact htest ⟨Nat.card T, ht'⟩ ⟨Nat.card F, lt_of_le_of_lt ht ht'⟩ hT hd hm
  have hF := F.eq_top_of_card_eq hc
  apply MulEquiv.ext
  intro x
  apply (mem_orderFiveFixedSubgroup_iff a x).mp
  change x ∈ F
  rw [hF]
  exact mem_top x

private theorem order2160_five_not_dvd_normalizer {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2160) (hfive : Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 216)
    (T : Subgroup G) (hT : Nat.card T = 9 ∨ Nat.card T = 27) :
    ¬ 5 ∣ Nat.card (normalizer (T : Set G)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (T : Set G)) 5 hd
  let f := T.normalizerMonoidHom
  have ha := order2160_no_five_action hT (f x) (hx ▸ orderOf_map_dvd f x)
  have hk : x ∈ f.ker := MonoidHom.mem_ker.mpr ha
  rw [show f.ker = _ from Subgroup.normalizerMonoidHom_ker T] at hk
  have hxT : (x : G) ∈ centralizer (T : Set G) := hk
  let C := zpowers (x : G)
  have hC : Nat.card C = 5 := by rw [Nat.card_zpowers, Subgroup.orderOf_coe x, hx]
  let P : Sylow 5 G := Sylow.ofCard C (by rw [hC, hG]; decide +kernel)
  have hcen : T ≤ centralizer (C : Set G) := by
    change T ≤ centralizer (zpowers (x : G) : Set G)
    rw [Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
    exact hxT
  have hle : T ≤ normalizer (P : Set G) :=
    hcen.trans (Subgroup.centralizer_le_normalizer _)
  have hdiv : Nat.card T ∣ Nat.card (normalizer (P : Set G)) := Subgroup.card_dvd_of_le hle
  have he := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hG] at he
  rcases hfive with hf | hf <;> rw [hf] at he
  · have h60 : Nat.card (normalizer (P : Set G)) = 60 := by omega
    rw [h60] at hdiv
    rcases hT with h | h <;> rw [h] at hdiv <;> norm_num at hdiv
  · have h10 : Nat.card (normalizer (P : Set G)) = 10 := by omega
    rw [h10] at hdiv
    rcases hT with h | h <;> rw [h] at hdiv <;> norm_num at hdiv

private theorem order2160_ternary_normalizer {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2160)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (T : Subgroup G) (hT : Nat.card T = 9 ∨ Nat.card T = 27) :
    (normalizer (T : Set G)).normalCore = ⊥ ∧ 9 ≤ (normalizer (T : Set G)).index := by
  let H := normalizer (T : Set G)
  have hf := order2160_five_not_dvd_normalizer hG (order2160_radical_free_sylow_five_count hG hrad) T hT
  have hd : Nat.card H ∣ 432 := dvd_432_of_dvd_2160 (hG ▸ H.card_subgroup_dvd_card) hf
  have hcore := hrad H.normalCore inferInstance
    (isSolvable_of_card_dvd_432 ((Subgroup.card_dvd_of_le H.normalCore_le).trans hd))
  refine ⟨hcore, ?_⟩
  have h := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at h
  change 9 ≤ H.index
  by_contra! hlow
  exact (by decide : ¬ 2160 ∣ Nat.factorial 8) (h.trans (Nat.factorial_dvd_factorial (by omega)))

private theorem order2160_index_of_shared_nine {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 2160)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (hP : ∀ P : Sylow 3 G, Nat.card P = 27)
    (P Q : Sylow 3 G) (hne : P ≠ Q)
    (hR : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = 9) :
    ∃ H : Subgroup G, H.normalCore = ⊥ ∧ (H.index = 10 ∨ H.index = 20) := by
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let H := Subgroup.normalizer (R : Set G)
  have hle (T : Sylow 3 G) (hRT : R ≤ T) : (T : Subgroup G) ≤ H := by
    let U := R.subgroupOf (T : Subgroup G)
    have hU : Nat.card U = 9 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have h := U.card_mul_index
    rw [hU, hP T] at h
    have hidx : U.index = (Nat.card T).minFac := by
      rw [hP T, show Nat.minFac 27 = 3 by decide +kernel]
      omega
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hRT).mp
      (Subgroup.normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  obtain ⟨hcore, hHi⟩ := order2160_ternary_normalizer hG hrad R (Or.inl hR)
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow 3 H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hlo : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
  have hP' : Nat.card P' = 27 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P)
  have hprod := P'.card_mul_index
  rw [hP'] at hprod
  have hHprod := H.card_mul_index
  rw [hG] at hHprod
  have hprod' : 27 * (P'.index * H.index) = 2160 := by
    rw [← Nat.mul_assoc, hprod, hHprod]
  have hj : P'.index * H.index = 80 := by omega
  have hd := P'.card_dvd_index
  have hm := card_sylow_modEq_one 3 H
  have hindex : H.index ∣ 80 := hj ▸ dvd_mul_left _ _
  have hHpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have hq : P'.index = 80 / H.index := by
    rw [← hj, Nat.mul_div_cancel _ hHpos]
  have htest : ∀ i : Fin 81, 9 ≤ i.val → i.val ∣ 80 → ∀ c : Fin 81,
      1 < c.val → c.val ∣ 80 / i.val → c.val ≡ 1 [MOD 3] → i.val = 10 ∨ i.val = 20 := by decide +kernel
  have hkle : P'.index ≤ 80 := by rw [hq]; exact Nat.div_le_self _ _
  have hkpos : 0 < P'.index := Nat.pos_of_ne_zero (P' : Subgroup H).index_ne_zero_of_finite
  exact ⟨H, hcore, htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hindex)⟩ hHi hindex
    ⟨_, Nat.lt_succ_of_le ((Nat.le_of_dvd hkpos hd).trans hkle)⟩ hlo (hq ▸ hd) hm⟩

/-- Every radical-free group of order 2160 has a faithful transitive coset action of degree ten or twenty. -/
theorem order2160_radical_free_index_ten_or_twenty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2160)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    ∃ H : Subgroup G, H.normalCore = ⊥ ∧ (H.index = 10 ∨ H.index = 20) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  have hP (T : Sylow 3 G) : Nat.card T = 27 ∧ T.index = 80 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 80) hG (by decide)
  let H := normalizer (P : Set G)
  obtain ⟨hcore, hidx⟩ := order2160_ternary_normalizer hG hrad (P : Subgroup G) (Or.inr (hP P).1)
  have hcard : H.index = Nat.card (Sylow 3 G) := P.card_eq_index_normalizer.symm
  have hd : H.index ∣ 80 := hcard.symm ▸ (hP P).2 ▸ P.card_dvd_index
  have hm : H.index ≡ 1 [MOD 3] := by rw [hcard]; exact card_sylow_modEq_one 3 G
  have h5 := order2160_five_not_dvd_normalizer hG (order2160_radical_free_sylow_five_count hG hrad)
    (P : Subgroup G) (Or.inr (hP P).1)
  have hprod := H.card_mul_index
  rw [hG] at hprod
  have h16 : H.index ≠ 16 := by
    intro he
    rw [he] at hprod
    have h135 : Nat.card H = 135 := by omega
    apply h5
    change 5 ∣ Nat.card H
    rw [h135]
    decide
  have ht : ∀ i : Fin 81, 9 ≤ i.val → i.val ∣ 80 → i.val ≡ 1 [MOD 3] → i.val ≠ 16 →
      i.val = 10 ∨ i.val = 40 := by decide +kernel
  rcases ht ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hidx hd hm h16 with h | h
  · exact ⟨H, hcore, Or.inl h⟩
  · obtain ⟨U, V, huv, h9⟩ := order1080_shared_nine_of_forty_sylow_three
      (fun T => (hP T).1) (hcard.symm.trans h)
    exact order2160_index_of_shared_nine hG hrad (fun T => (hP T).1) U V huv h9

end Erdos1160
