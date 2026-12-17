module

public import Erdos1160.NormalPrime

import Erdos1160.External.Burnside.Burnside
import Erdos1160.FourSylowThree
import Erdos1160.PrimeCycleNormalizer
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow eleven action at order 1980

A group with trivial solvable radical has 45 Sylow eleven subgroups. A
proper normal subgroup cannot contain their prime, and the Frattini
argument excludes a proper normal subgroup divisible by five.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem solvable_of_card_dvd_two_prime_powers {G : Type*} [Group G] [Finite G]
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (a b : ℕ) (h : Nat.card G ∣ p ^ a * q ^ b) :
    Group.IsSolvable G := by
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨u, _, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hc
  obtain ⟨v, _, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp hd
  exact burnside_solvable he

private theorem le_centralizer_of_coprime_prime_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P H : Subgroup G) (hP : Nat.card P = p)
    (hle : H ≤ normalizer (P : Set G)) (hcop : (Nat.card H).Coprime (p - 1)) :
    H ≤ centralizer (P : Set G) := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let f := P.normalizerMonoidHom.comp (Subgroup.inclusion hle)
  have hAut : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime (Fact.out : p.Prime)]
  have hRange : Nat.card f.range = 1 := Nat.eq_one_of_dvd_coprimes hcop
    (Subgroup.card_range_dvd f) (hAut ▸ f.range.card_subgroup_dvd_card)
  have hf : f.ker = ⊤ := Subgroup.index_eq_one.mp ((Subgroup.index_ker f).trans hRange)
  intro x hx
  have hs : (⟨x, hx⟩ : H) ∈ f.ker := hf.symm ▸ Subgroup.mem_top _
  change (⟨x, hle hx⟩ : normalizer (P : Set G)) ∈ P.normalizerMonoidHom.ker at hs
  rw [Subgroup.normalizerMonoidHom_ker] at hs
  exact hs

private theorem solvable_of_central_sylow_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hcentral : normalizer (P : Set G) ≤ centralizer (P : Set G))
    (hK : Group.IsSolvable (MonoidHom.transferSylow P hcentral).ker) : Group.IsSolvable G := by
  let : Group.IsSolvable (MonoidHom.transferSylow P hcentral).ker := hK
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  exact Group.isSolvable_of_ker_le_range (MonoidHom.transferSylow P hcentral).ker.subtype
    (MonoidHom.transferSylow P hcentral) (by rw [Subgroup.range_subtype])

private theorem solvable_of_eleven_and_small_quotient {G : Type*} [Group G] [Finite G]
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (a b : ℕ) [Fact (Nat.Prime 11)]
    (P : Sylow 11 G) (hindex : P.index ∣ p ^ a * q ^ b)
    (h : (P : Subgroup G).Normal ∨ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    Group.IsSolvable G := by
  rcases h with hn | hc
  · let : (P : Subgroup G).Normal := hn
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    let : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
      solvable_of_card_dvd_two_prime_powers p q a b (P.index_eq_card ▸ hindex)
    exact Group.isSolvable_of_subgroup_quotient (P : Subgroup G)
  · apply solvable_of_central_sylow_normalizer P hc
    exact solvable_of_card_dvd_two_prime_powers p q a b
      ((MonoidHom.ker_transferSylow_isComplement' P hc).index_eq_card ▸ hindex)

private theorem isSolvable_of_card_495 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 495) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 45) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 45 := hi ▸ P.card_dvd_index
  have hcases : ∀ d : Fin 46, (d : ℕ) ∣ 45 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 45 := by decide +kernel
  apply solvable_of_eleven_and_small_quotient 3 5 2 1 P (hi ▸ dvd_rfl)
  rcases hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 11 G) with hs | hs
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact Or.inl P.normal_of_subsingleton
  · right
    let H := normalizer (P : Set G)
    have hh := H.card_mul_index
    rw [show H.index = 45 from P.card_eq_index_normalizer.symm.trans hs, hG] at hh
    have hH : Nat.card H = 11 := by omega
    exact le_centralizer_of_coprime_prime_normalizer (P : Subgroup G) H hP le_rfl
      (by rw [hH]; decide)

private theorem isSolvable_of_card_990 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 990) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 495) hG (by decide)
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hc : normalizer (P : Set G) ≤ centralizer (P : Set G) :=
    IsCyclic.normalizer_le_centralizer (P := P) (by rw [hG]; decide) inferInstance
  apply solvable_of_central_sylow_normalizer P hc
  exact isSolvable_of_card_495 ((MonoidHom.ker_transferSylow_isComplement' P hc).index_eq_card.symm.trans hi)

private theorem isSolvable_of_card_220 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 220) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 11 G := default
  obtain ⟨_, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 20) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 20 := hi ▸ P.card_dvd_index
  have hcases : ∀ d : Fin 21, (d : ℕ) ∣ 20 → (d : ℕ) ≡ 1 [MOD 11] → (d : ℕ) = 1 := by
    decide +kernel
  have hs := hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
    (card_sylow_modEq_one 11 G)
  let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp hs.le
  exact solvable_of_eleven_and_small_quotient 2 5 2 1 P (hi ▸ dvd_rfl) (Or.inl P.normal_of_subsingleton)

private theorem isSolvable_of_card_396 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 396) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 36) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 36 := hi ▸ P.card_dvd_index
  have hcases : ∀ d : Fin 37, (d : ℕ) ∣ 36 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 12 := by decide +kernel
  apply solvable_of_eleven_and_small_quotient 2 3 2 2 P (hi ▸ dvd_rfl)
  rcases hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 11 G) with hs | hs
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact Or.inl P.normal_of_subsingleton
  · right
    let H := normalizer (P : Set G)
    have hh := H.card_mul_index
    rw [show H.index = 12 from P.card_eq_index_normalizer.symm.trans hs, hG] at hh
    have hH : Nat.card H = 33 := by omega
    exact le_centralizer_of_coprime_prime_normalizer (P : Subgroup G) H hP le_rfl
      (by rw [hH]; decide)

/-- A quotient obtained by removing two, four, five, or nine from 1980 is solvable. -/
theorem order1980_small_quotient_solvable {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 990 ∨ Nat.card G = 495 ∨ Nat.card G = 396 ∨ Nat.card G = 220) :
    Group.IsSolvable G := by
  rcases h with h | h | h | h
  · exact isSolvable_of_card_990 h
  · exact isSolvable_of_card_495 h
  · exact isSolvable_of_card_396 h
  · exact isSolvable_of_card_220 h

/-- A Sylow eleven subgroup at order 1980 has order eleven and index 180. -/
theorem order1980_sylow_eleven_card_index {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ P.index = 180 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 180) hG (by decide)

/-- At order 1980, a trivial solvable radical forces 45 Sylow eleven subgroups. -/
theorem order1980_radical_free_sylow_eleven_count {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 11 G) = 45 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hi⟩ := order1980_sylow_eleven_card_index hG P
  have hd : Nat.card (Sylow 11 G) ∣ 180 := hi ▸ P.card_dvd_index
  have hcases : ∀ d : Fin 181, (d : ℕ) ∣ 180 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 12 ∨ (d : ℕ) = 45 := by decide +kernel
  rcases hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 11 G) with hs | hs | hs
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot := hrad P P.normal_of_subsingleton inferInstance
    rw [hbot, Subgroup.card_bot] at hP
    omega
  · change Nat.card (Sylow 11 G) = 12 at hs
    let u := MulAction.toPermHom G (Sylow 11 G)
    let H := normalizer (P : Set G)
    have hUH : u.ker ≤ H := by
      intro g hg
      apply Sylow.smul_eq_iff_mem_normalizer.mp
      exact congrArg (fun x : Perm (Sylow 11 G) => x P) (MonoidHom.mem_ker.mp hg)
    have hH : Nat.card H = 165 := by
      have h := H.card_mul_index
      rw [show H.index = 12 from P.card_eq_index_normalizer.symm.trans hs, hG] at h
      omega
    have hk : ¬ 11 ∣ Nat.card u.ker := not_dvd_card_sylow_action_ker_of_card_eq_prime
      (fun Q => (order1980_sylow_eleven_card_index hG Q).1) (by rw [hs]; decide)
    have hk15 : Nat.card u.ker ∣ 15 :=
      ((Fact.out : Nat.Prime 11).coprime_iff_not_dvd.mpr hk).symm.dvd_of_dvd_mul_left
        (show Nat.card u.ker ∣ 165 from hH ▸ Subgroup.card_dvd_of_le hUH)
    have hbot := hrad u.ker inferInstance
      (solvable_of_card_dvd_two_prime_powers 3 5 1 1 hk15)
    let e : Sylow 11 G ≃ Fin 12 := (Finite.equivFin _).trans (finCongr hs)
    let f := e.permCongrHom.toMonoidHom.comp u
    have hf : Function.Injective f := e.permCongrHom.injective.comp ((MonoidHom.ker_eq_bot_iff u).mp hbot)
    let C := (P : Subgroup G).map f
    have hC : Nat.card C = 11 := (Subgroup.card_map_of_injective hf).trans hP
    have hdvd : Nat.card (H.map f) ∣ 110 :=
      (Subgroup.card_dvd_of_le (Subgroup.le_normalizer_map f)).trans
        (card_normalizer_of_prime_cycle_dvd (p := 11) C hC)
    rw [Subgroup.card_map_of_injective hf, hH] at hdvd
    exact ((by decide : ¬ 165 ∣ 110) hdvd).elim
  · exact hs

/-- When there are 45 Sylow eleven subgroups, their normalizers have order 44. -/
theorem order1980_sylow_eleven_normalizer_card {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980) (hs : Nat.card (Sylow 11 G) = 45)
    (P : Sylow 11 G) : Nat.card (normalizer (P : Set G)) = 44 := by
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hG] at h
  omega

private theorem sylow_eleven_le_of_normal {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980) (N : Subgroup G) [N.Normal]
    (h11 : 11 ∣ Nat.card N) (P : Sylow 11 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 11 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 11 * 11 ∣ 1980) (hm ▸ Nat.mul_dvd_mul h11 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hR : Nat.card R = 1 :=
    Nat.eq_one_of_dvd_coprimes ((Fact.out : Nat.Prime 11).coprime_iff_not_dvd.mpr hQ)
      ((order1980_sylow_eleven_card_index hG P).1 ▸ (P : Subgroup G).card_map_dvd f)
      R.card_subgroup_dvd_card
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

private theorem proper_normal_with_eleven_isSolvable {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980) (hs : Nat.card (Sylow 11 G) = 45)
    (N : Subgroup G) [N.Normal] (hNt : N ≠ ⊤) (h11 : 11 ∣ Nat.card N) : Group.IsSolvable N := by
  let P : Sylow 11 G := default
  let T := P.subtype (sylow_eleven_le_of_normal hG N h11 P)
  have hT : Nat.card T = 11 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (sylow_eleven_le_of_normal hG N h11 P)).toEquiv).trans
      (order1980_sylow_eleven_card_index hG P).1
  have hlow : 45 ≤ Nat.card (Sylow 11 N) := by
    rw [← hs]
    exact Nat.card_le_card_of_injective (fun Q : Sylow 11 G => Q.subtype (sylow_eleven_le_of_normal hG N h11 Q))
      (fun _ _ => Sylow.subtype_injective)
  have hcount := Nat.le_of_dvd (Nat.pos_of_ne_zero (T : Subgroup N).index_ne_zero_of_finite) T.card_dvd_index
  have hlarge : 495 ≤ Nat.card N := by rw [← T.card_mul_index, hT]; omega
  have hi2 : 2 ≤ N.index := by
    have hn0 := N.index_ne_zero_of_finite
    have hn1 : N.index ≠ 1 := fun h => hNt (Subgroup.index_eq_one.mp h)
    omega
  have hi4 : N.index ≤ 4 := by
    by_contra! h
    have hm := Nat.mul_le_mul hlarge (show 5 ≤ N.index by omega)
    rw [N.card_mul_index, hG] at hm
    omega
  have hcases : Nat.card N = 495 ∨ Nat.card N = 660 ∨ Nat.card N = 990 := by
    have hm := N.card_mul_index
    rw [hG] at hm
    rcases (show N.index = 4 ∨ N.index = 3 ∨ N.index = 2 by omega) with h | h | h
    · rw [h] at hm
      exact Or.inl (by omega)
    · rw [h] at hm
      exact Or.inr (Or.inl (by omega))
    · rw [h] at hm
      exact Or.inr (Or.inr (by omega))
  rcases hcases with h | h | h
  · exact isSolvable_of_card_495 h
  · have hm := T.card_mul_index
    rw [hT, h] at hm
    have hi : T.index = 60 := by omega
    have hd : Nat.card (Sylow 11 N) ∣ 60 := hi ▸ T.card_dvd_index
    have hf : ∀ d : Fin 61, 45 ≤ d.val → d.val ∣ 60 → d.val % 11 = 1 → False := by
      decide +kernel
    exact (hf ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hlow hd
      (card_sylow_modEq_one 11 N)).elim
  · exact isSolvable_of_card_990 h

private theorem not_five_dvd_card_normal_of_not_eleven {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980) (hs : Nat.card (Sylow 11 G) = 45)
    (N : Subgroup G) [N.Normal] (h11 : ¬ 11 ∣ Nat.card N) : ¬ 5 ∣ Nat.card N := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro h5
  obtain ⟨k, hk⟩ := h5
  have hkc : ¬ 5 ∣ k := by
    intro h
    have hd : 5 * 5 ∣ Nat.card N := hk ▸ Nat.mul_dvd_mul_left 5 h
    exact (by decide : ¬ 5 * 5 ∣ 1980) (hd.trans (hG ▸ N.card_subgroup_dvd_card))
  let Q : Sylow 5 N := default
  have hQ : Nat.card Q = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := k) (by simpa only [pow_one] using hk) hkc).1
  let R := (Q : Subgroup N).map N.subtype
  let H := normalizer (R : Set G)
  have hR : Nat.card R = 5 := (Subgroup.card_map_of_injective N.subtype_injective).trans hQ
  have hsTop : H ⊔ N = ⊤ := Q.normalizer_sup_eq_top
  have hb : N.relIndex H = N.index := by
    rw [← Subgroup.relIndex_sup_right H N, hsTop, Subgroup.relIndex_top_right]
  have hNi : 11 ∣ N.index := by
    have h : 11 ∣ Nat.card N * N.index := by rw [N.card_mul_index, hG]; decide
    exact ((Fact.out : Nat.Prime 11).dvd_mul.mp h).resolve_left h11
  have hHd : 11 ∣ Nat.card H := hNi.trans (hb ▸ Subgroup.relIndex_dvd_card (H := N) (K := H))
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 11 hHd
  let D := zpowers (x : G)
  have hD : Nat.card D = 11 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx)
  have hDH : D ≤ H := Subgroup.zpowers_le.mpr x.property
  have hDR : D ≤ centralizer (R : Set G) :=
    le_centralizer_of_coprime_prime_normalizer R D hR hDH (by rw [hD]; decide)
  let P : Sylow 11 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
  have hRP : R ≤ normalizer (P : Set G) :=
    (Subgroup.le_centralizer_iff.mp hDR).trans (Subgroup.centralizer_le_normalizer _)
  have hdiv : 5 ∣ 44 := hR ▸ order1980_sylow_eleven_normalizer_card hG hs P ▸ Subgroup.card_dvd_of_le hRP
  exact (by decide : ¬ 5 ∣ 44) hdiv

/-- A group of order 1980 with trivial solvable radical is simple. -/
theorem order1980_radical_free_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1980)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hs := order1980_radical_free_sylow_eleven_count hG hrad
  refine ⟨fun N hn => ?_⟩
  let : N.Normal := hn
  by_cases htop : N = ⊤
  · exact Or.inr htop
  left
  apply hrad N hn
  by_cases h11 : 11 ∣ Nat.card N
  · exact proper_normal_with_eleven_isSolvable hG hs N htop h11
  have h5 := not_five_dvd_card_normal_of_not_eleven hG hs N h11
  have hd : Nat.card N ∣ 11 * (5 * 36) := show Nat.card N ∣ 1980 from hG ▸ N.card_subgroup_dvd_card
  have hd180 : Nat.card N ∣ 5 * 36 :=
    ((Fact.out : Nat.Prime 11).coprime_iff_not_dvd.mpr h11).symm.dvd_of_dvd_mul_left hd
  have hd36 : Nat.card N ∣ 36 :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_left hd180
  exact solvable_of_card_dvd_two_prime_powers 2 3 2 2 hd36

end Erdos1160

/-- info: 'Erdos1160.order1980_radical_free_isSimpleGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1980_radical_free_isSimpleGroup

/-- info: 'Erdos1160.order1980_small_quotient_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1980_small_quotient_solvable
