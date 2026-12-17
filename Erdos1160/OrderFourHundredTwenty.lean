module

public import Erdos1160.OrderOneHundredFive
import Erdos1160.OrderSixty
import Erdos1160.PrimeNormalizerInvolution
import Erdos1160.SylowFourInvolutionFusion
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order four hundred twenty

A subgroup of index three or six forces a normal Sylow seven subgroup.
Transfer at a Sylow two subgroup gives the same conclusion when its
normalizer acts trivially. Otherwise all involutions are conjugate and
centralizing elements of orders five and seven gives index three.
-/

@[expose] public section

open CategoryTheory MulAction
open scoped Pointwise

namespace Erdos1160

private theorem normal_seven_of_subgroup_index_three_or_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 420) (H : Subgroup G) (hH : H.index = 3 ∨ H.index = 6) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let K := H.normalCore
  let : K.Normal := H.normalCore_normal
  have hidx : K.index ∣ 720 := H.index_normalCore_dvd_factorial_index.trans (by
    rcases hH with h | h <;> rw [h] <;> decide)
  have h7 : 7 ∣ Nat.card K := by
    have h : 7 ∣ Nat.card K * K.index := by rw [K.card_mul_index, hG]; decide
    exact (Nat.prime_seven.dvd_mul.mp h).resolve_right fun hn => (by decide : ¬ 7 ∣ 720) (hn.trans hidx)
  have hHK : Nat.card H ∣ 140 := by
    have h := H.card_mul_index
    rw [hG] at h
    rcases hH with hH | hH <;> rw [hH] at h
    · rw [show Nat.card H = 140 by omega]
    · rw [show Nat.card H = 70 by omega]; decide
  have hd : Nat.card K ∣ 140 :=
    (Subgroup.card_dvd_of_le H.normalCore_le).trans hHK
  obtain ⟨m, hm⟩ := h7
  have hm20 : m ∣ 20 := by
    rw [hm, show 140 = 7 * 20 by decide] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) hd
  have hcop : ¬ 7 ∣ m := fun h => (by decide : ¬ 7 ∣ 20) (h.trans hm20)
  let S : Sylow 7 K := Classical.choice inferInstance
  have hS : Nat.card S = 7 ∧ S.index = m := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := m) (by simpa using hm) hcop
  have hsd : Nat.card (Sylow 7 K) ∣ 20 := (hS.2 ▸ S.card_dvd_index).trans hm20
  have hbound : Nat.card (Sylow 7 K) ≤ 20 := Nat.le_of_dvd (by decide) hsd
  have hone : Nat.card (Sylow 7 K) = 1 := by
    have hcases : ∀ d : Fin 21, (d : ℕ) ∣ 20 → (d : ℕ) % 7 = 1 → (d : ℕ) = 1 := by decide +kernel
    exact hcases ⟨_, Nat.lt_succ_of_le hbound⟩ hsd (card_sylow_modEq_one 7 K)
  let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let P : Subgroup K := S
  let : P.Characteristic := S.characteristic_of_normal S.normal_of_subsingleton
  exact ⟨P.map K.subtype, inferInstance, (Subgroup.card_map_of_injective K.subtype_injective).trans hS.1⟩

private theorem normal_seven_of_central_sylow_two_normalizer {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (Q : Sylow 2 G) (hQ : Q.index = 105)
    (hcentral : Subgroup.normalizer (Q : Set G) ≤ Subgroup.centralizer (Q : Set G)) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let K := (MonoidHom.transferSylow Q hcentral).ker
  have hK : Nat.card K = 105 :=
    (MonoidHom.ker_transferSylow_isComplement' Q hcentral).index_eq_card.symm.trans hQ
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_seven_of_card_one_hundred_five hK
  let S : Sylow 7 K := Sylow.ofCard P (by rw [hP, hK]; decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  exact ⟨P.map K.subtype, inferInstance, (Subgroup.card_map_of_injective K.subtype_injective).trans hP⟩

private theorem card_sylow_five_cases_four_hundred_twenty {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 420) (P : Sylow 5 G) :
    Nat.card P = 5 ∧ (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨
      Nat.card (Sylow 5 G) = 21) := by
  have hP : Nat.card P = 5 ∧ P.index = 84 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 84) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 84 := hP.2 ▸ P.card_dvd_index
  have hle : Nat.card (Sylow 5 G) ≤ 84 := Nat.le_of_dvd (by decide) hd
  have hcases : ∀ d : Fin 85, (d : ℕ) ∣ 84 → (d : ℕ) % 5 = 1 →
      (d : ℕ) = 1 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 21 := by decide +kernel
  exact ⟨hP.1, hcases ⟨_, Nat.lt_succ_of_le hle⟩ hd (card_sylow_modEq_one 5 G)⟩

private theorem card_sylow_seven_cases_four_hundred_twenty {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 420) (P : Sylow 7 G) :
    Nat.card P = 7 ∧ (Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15) := by
  have hP : Nat.card P = 7 ∧ P.index = 60 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 60) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 60 := hP.2 ▸ P.card_dvd_index
  have hle : Nat.card (Sylow 7 G) ≤ 60 := Nat.le_of_dvd (by decide) hd
  have hcases : ∀ d : Fin 61, (d : ℕ) ∣ 60 → (d : ℕ) % 7 = 1 →
      (d : ℕ) = 1 ∨ (d : ℕ) = 15 := by decide +kernel
  exact ⟨hP.1, hcases ⟨_, Nat.lt_succ_of_le hle⟩ hd (card_sylow_modEq_one 7 G)⟩

private theorem four_dvd_card_normalizer {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 420) (H : Subgroup G) (hidx : H.index = 1 ∨ H.index = 15 ∨ H.index = 21) :
    4 ∣ Nat.card H := by
  have h := H.card_mul_index
  rw [hG] at h
  rcases hidx with hh | hh | hh <;> rw [hh] at h
  · rw [show Nat.card H = 420 by omega]; decide
  · rw [show Nat.card H = 28 by omega]; decide
  · rw [show Nat.card H = 20 by omega]; decide

private theorem sq_eq_one_of_fourth_eq_one_of_nocyclic_sylow_two {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (hG : Nat.card G = 420) (Q : Sylow 2 G) (hQ : ¬ IsCyclic Q)
    (x : G) (hx : x ^ 4 = 1) : x ^ 2 = 1 := by
  have hxcard : Nat.card (Subgroup.zpowers x) ∣ 2 ^ 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr hx
  have hp : IsPGroup 2 (Subgroup.zpowers x) := isPGroup_iff_card_dvd_pow.mpr ⟨2, hxcard⟩
  obtain ⟨T, hT⟩ := hp.exists_le_sylow
  obtain ⟨g, hg⟩ := exists_smul_eq G T Q
  have hxQ : MulAut.conj g x ∈ (Q : Subgroup G) := by
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) _ (hT (Subgroup.mem_zpowers x))
  have hQc : Nat.card Q = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 105) hG (by decide)).1
  rcases order_four_models Q hQc with h | h <;> obtain ⟨e⟩ := h
  · exact (hQ ((MulEquiv.isCyclic e).mpr inferInstance)).elim
  have hy : (⟨MulAut.conj g x, hxQ⟩ : Q) ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, pow_two, IsKleinFour.mul_self]
  apply (MulAut.conj g).injective
  rw [map_pow, map_one]
  exact congrArg (fun q : Q => (q : G)) hy

private theorem card_dvd_centralizer_singleton_of_isConj {G : Type*} [Group G] [Finite G]
    {t u : G} (h : IsConj u t) (P : Subgroup G) (hu : u ∈ Subgroup.centralizer (P : Set G)) :
    Nat.card P ∣ Nat.card (Subgroup.centralizer ({t} : Set G)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  let e := MulAut.conj g
  have het : e u = t := hg
  have hle : P.map e.toMonoidHom ≤ Subgroup.centralizer ({t} : Set G) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, ← het]
    change e x * e u = e u * e x
    rw [← map_mul, ← map_mul, hu x hx]
  have hd := Subgroup.card_dvd_of_le hle
  rwa [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective] at hd

private theorem centralizer_involution_index_three {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (hG : Nat.card G = 420) (Q : Sylow 2 G) (hQ : Nat.card Q = 4)
    (hsq : ∀ x : G, x ^ 4 = 1 → x ^ 2 = 1)
    (hconj : ∀ {x y : G}, orderOf x = 2 → orderOf y = 2 → IsConj x y)
    {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2)
    (P R : Subgroup G) (hP : Nat.card P = 5) (hR : Nat.card R = 7)
    (huP : u ∈ Subgroup.centralizer (P : Set G)) (hvR : v ∈ Subgroup.centralizer (R : Set G)) :
    ∃ t : G, (Subgroup.centralizer ({t} : Set G)).index = 3 := by
  classical
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQ]; decide)
  let t := (q : G)
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe q).trans hq
  let C := Subgroup.centralizer ({t} : Set G)
  have hpow (x : Q) : (x : G) ^ 4 = 1 := by
    have h := pow_card_eq_one' (x := x)
    change Nat.card Q = 4 at hQ
    have hx : x ^ 4 = 1 := hQ ▸ h
    exact congrArg (fun z : Q => (z : G)) hx
  have hcomm (x y : Q) : x * y = y * x := by
    rcases order_four_models Q hQ with h | h <;> obtain ⟨e⟩ := h <;>
      exact e.injective (by simp only [map_mul, mul_comm])
  have hQle : (Q : Subgroup G) ≤ C := by
    intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact congrArg (fun z : Q => (z : G)) (hcomm ⟨x, hx⟩ q)
  have hC4 : 4 ∣ Nat.card C := hQ ▸ Subgroup.card_dvd_of_le hQle
  have hC5 : 5 ∣ Nat.card C := hP ▸ card_dvd_centralizer_singleton_of_isConj (hconj hu ht) P huP
  have hC7 : 7 ∣ Nat.card C := hR ▸ card_dvd_centralizer_singleton_of_isConj (hconj hv ht) R hvR
  have hC140 : 140 ∣ Nat.card C := (by decide : Nat.Coprime 20 7).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd hC4 hC5) hC7
  have hCne : C ≠ ⊤ := by
    intro htop
    have hcentral (a : G) : a * t = t * a := Subgroup.mem_centralizer_singleton_iff.mp
      (show a ∈ C from htop ▸ Subgroup.mem_top a)
    have hcases (x : Q) : x = 1 ∨ x = q := by
      by_cases hx : x = 1
      · exact Or.inl hx
      · have hxne : (x : G) ≠ 1 := fun hh => hx (Subtype.ext hh)
        have hx2 : orderOf (x : G) = 2 := orderOf_eq_prime (hsq _ (hpow x)) hxne
        obtain ⟨a, ha⟩ := isConj_iff.mp (hconj ht hx2)
        rw [hcentral, mul_inv_cancel_right] at ha
        exact Or.inr (Subtype.ext ha.symm)
    let f : Bool → Q := fun b => if b then q else 1
    have hf : Function.Surjective f := by
      intro x
      rcases hcases x with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hh := Nat.card_le_card_of_surjective f hf
    change Nat.card Q ≤ Nat.card Bool at hh
    rw [hQ, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hh
    omega
  have hcases : Nat.card C = 140 ∨ Nat.card C = 420 := by
    have hd : Nat.card C ∣ 420 := hG ▸ C.card_subgroup_dvd_card
    have hle : Nat.card C ≤ 420 := Nat.le_of_dvd (by decide) hd
    have h : ∀ d : Fin 421, (d : ℕ) ∣ 420 → 140 ∣ (d : ℕ) →
        (d : ℕ) = 140 ∨ (d : ℕ) = 420 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le hle⟩ hd hC140
  have hC : Nat.card C = 140 := hcases.resolve_right fun h => hCne (C.eq_top_of_card_eq (h.trans hG.symm))
  exact ⟨t, by rw [C.index_eq_card_div, hG, hC]⟩

/-- Every group of order 420 has a normal Sylow seven subgroup. -/
theorem exists_normal_seven_of_card_four_hundred_twenty {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 420) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let Q : Sylow 2 G := Classical.choice inferInstance
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 105) hG (by decide)
  by_cases hcentral : Subgroup.normalizer (Q : Set G) ≤ Subgroup.centralizer (Q : Set G)
  · exact normal_seven_of_central_sylow_two_normalizer Q hQ.2 hcentral
  have hQnc : ¬ IsCyclic Q := fun hcyc => hcentral (hcyc.normalizer_le_centralizer (by rw [hG]; decide))
  have hsq := sq_eq_one_of_fourth_eq_one_of_nocyclic_sylow_two hG Q hQnc
  let P : Sylow 5 G := Classical.choice inferInstance
  let R : Sylow 7 G := Classical.choice inferInstance
  obtain ⟨hP, hp⟩ := card_sylow_five_cases_four_hundred_twenty hG P
  obtain ⟨hR, hr⟩ := card_sylow_seven_cases_four_hundred_twenty hG R
  rcases hr with hr | hr
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hr.le
    exact ⟨R, R.normal_of_subsingleton, hR⟩
  by_cases h6 : Nat.card (Sylow 5 G) = 6
  · exact normal_seven_of_subgroup_index_three_or_six hG (Subgroup.normalizer (P : Set G))
      (Or.inr (P.card_eq_index_normalizer.symm.trans h6))
  have hp4 : 4 ∣ Nat.card (Subgroup.normalizer (P : Set G)) := by
    apply four_dvd_card_normalizer hG
    rw [← P.card_eq_index_normalizer]
    rcases hp with hp | hp | hp
    · exact Or.inl hp
    · exact False.elim (h6 hp)
    · exact Or.inr (Or.inr hp)
  have hr4 : 4 ∣ Nat.card (Subgroup.normalizer (R : Set G)) :=
    four_dvd_card_normalizer hG _ (Or.inr (Or.inl (R.card_eq_index_normalizer.symm.trans hr)))
  obtain ⟨u, hune, hu2, huP⟩ := exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    Nat.prime_five (P : Subgroup G) hP hp4 hsq
  obtain ⟨v, hvne, hv2, hvR⟩ := exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    Nat.prime_seven (R : Subgroup G) hR hr4 hsq
  obtain ⟨t, ht⟩ := centralizer_involution_index_three hG Q hQ.1 hsq
    (isConj_of_orderOf_eq_two_of_noncentral_sylow_four Q hQ.1 hcentral)
    (orderOf_eq_prime hu2 hune) (orderOf_eq_prime hv2 hvne) (P : Subgroup G) (R : Subgroup G)
    hP hR huP hvR
  exact normal_seven_of_subgroup_index_three_or_six hG _ (Or.inl ht)

/-- There are at most 1740 isomorphism classes of groups of order 420. -/
theorem g_four_hundred_twenty_le : g 420 ≤ 1740 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 420} =
      {G : FiniteGrp.{0} | Nat.card G = 420 ∧ HasNormalPrime 7 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_seven_of_card_four_hundred_twenty h⟩, And.left⟩
  calc
    g 420 = gWith (HasNormalPrime 7) 420 := by
      unfold g gWith
      rw [horders]
    _ ≤ 60 * g 60 := normal_prime_classes_le 7 60 (by decide)
    _ ≤ 1740 := Nat.mul_le_mul_left 60 g_sixty_le_twenty_nine

/--
info: 'Erdos1160.exists_normal_seven_of_card_four_hundred_twenty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_seven_of_card_four_hundred_twenty

/-- info: 'Erdos1160.g_four_hundred_twenty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_twenty_le

end Erdos1160
