module

public import Erdos1160.Definitions
public import Mathlib.Algebra.Group.Subgroup.Defs

import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.FourSylowThree
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.PointwiseSix
import Erdos1160.PrimeCycleNormalizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order one thousand one hundred four

Twenty-four Sylow twenty-three subgroups give a normal section of order 552
through the permutation kernel or sign. At order 552, transfer from a
self-normalizing Sylow subgroup gives a complement of order 24, whose
automorphism group has order coprime to twenty-three.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private def twentyThreeCycle : Perm (Fin 24) := Fin.cycleRange 22

private def twentyThreeReversal : Perm (Fin 24) := swap 1 22 * swap 2 21 * swap 3 20 *
  swap 4 19 * swap 5 18 * swap 6 17 * swap 7 16 * swap 8 15 * swap 9 14 * swap 10 13 * swap 11 12

private theorem twentyThreeCycle_order : orderOf twentyThreeCycle = 23 := by
  let : Fact (Nat.Prime 23) := ⟨(by decide : Nat.Prime 23)⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem twentyThreeReversal_conj : twentyThreeReversal * twentyThreeCycle * twentyThreeReversal⁻¹ = twentyThreeCycle⁻¹ := by
  apply Perm.ext
  decide +kernel

private theorem twentyThreeReversal_sign : Perm.sign twentyThreeReversal = -1 := by
  simp [twentyThreeReversal, map_mul]

/-- The normalizer of an order-twenty-three subgroup on twenty-four letters contains an odd permutation. -/
private theorem exists_odd_mem_normalizer_order_twenty_three_perm_twenty_four (C : Subgroup (Perm (Fin 24)))
    (hC : Nat.card C = 23) : ∃ r : Perm (Fin 24), r ∈ Subgroup.normalizer (C : Set (Perm (Fin 24))) ∧
      Perm.sign r = -1 := by
  let : Fact (Nat.Prime 23) := ⟨(by decide : Nat.Prime 23)⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 23 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Perm (Fin 24)) = 23 := (Subgroup.orderOf_coe x).trans hx
  have hgen : Subgroup.zpowers (x : Perm (Fin 24)) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property) <| by
      rw [Nat.card_zpowers, hx', hC]
  have hconj : IsConj twentyThreeCycle (x : Perm (Fin 24)) := Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_prime_on_succ (p := 23) twentyThreeCycle twentyThreeCycle_order).trans (cycleType_order_prime_on_succ (p := 23) _ hx').symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hu' : (MulAut.conj u) twentyThreeCycle = (x : Perm (Fin 24)) := hu
  let r := (MulAut.conj u) twentyThreeReversal
  have hrx : r * (x : Perm (Fin 24)) * r⁻¹ = (x : Perm (Fin 24))⁻¹ := by
    simpa only [map_mul, map_inv, r, hu'] using congrArg (MulAut.conj u) twentyThreeReversal_conj
  refine ⟨r, ?_, ?_⟩
  · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [← hgen, MonoidHom.map_zpowers]
    change Subgroup.zpowers (r * (x : Perm (Fin 24)) * r⁻¹) = Subgroup.zpowers (x : Perm (Fin 24))
    rw [hrx, Subgroup.zpowers_inv]
  · simp [r, MulAut.conj_apply, twentyThreeReversal_sign, mul_assoc]

private abbrev Ambient := Perm (Fin 24)

private theorem card_even_normalizer_order_twenty_three_perm_twenty_four_dvd (C : Subgroup Ambient)
    (hC : Nat.card C = 23) :
    Nat.card (Perm.sign.comp (Subgroup.normalizer (C : Set Ambient)).subtype).ker ∣ 253 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let N := Subgroup.normalizer (C : Set Ambient)
  let s := Perm.sign.comp N.subtype
  obtain ⟨r, hr, hsign⟩ := exists_odd_mem_normalizer_order_twenty_three_perm_twenty_four C hC
  have hs : Function.Surjective s := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one s).trans ha.symm⟩
    · exact ⟨⟨r, hr⟩, hsign.trans ha.symm⟩
  have htwo : Nat.card s.range = 2 := by
    rw [MonoidHom.range_eq_top.mpr hs, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hN := card_normalizer_of_prime_cycle_dvd (p := 23) C hC
  change Nat.card N ∣ 506 at hN
  rw [← Subgroup.card_ker_mul_card_range s, htwo] at hN
  exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hN

private theorem sign_kernel_card_of_faithful_order1104_action {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 23)]
    (hG : Nat.card G = 1104) (P : Sylow 23 G) (hP : Nat.card P = 23)
    (hM : Nat.card (Subgroup.normalizer (P : Set G)) = 46)
    (f : G →* Ambient) (hf : Function.Injective f) :
    Nat.card (Perm.sign.comp f).ker = 552 := by
  let C := (P : Subgroup G).map f
  let M := Subgroup.normalizer (P : Set G)
  let N := Subgroup.normalizer (C : Set Ambient)
  let s := Perm.sign.comp N.subtype
  let t := Perm.sign.comp f
  have hC : Nat.card C = 23 := (Subgroup.card_map_of_injective hf).trans hP
  have hle : M.map f ≤ N := Subgroup.le_normalizer_map f
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x =>
    hle ⟨x, x.property, rfl⟩
  have ht : Nat.card t.range ≤ 2 := by
    have hUnits : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
    simpa only [Subgroup.card_top, hUnits] using
      t.range.card_le_of_le (show t.range ≤ ⊤ from le_top)
  have htr : Nat.card t.range = 2 := by
    by_contra! hne
    let : Subsingleton t.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let w : M →* s.ker := v.codRestrict s.ker fun x =>
      MonoidHom.mem_ker.mpr (show t x = 1 from
        congrArg Subtype.val (Subsingleton.elim (t.rangeRestrict x) 1))
    have hw : Function.Injective w := by
      intro x y h
      apply Subtype.ext
      apply hf
      exact congrArg (fun z : s.ker => ((z : N) : Ambient)) h
    have hd : Nat.card M ∣ 253 :=
      (Subgroup.card_dvd_of_injective w hw).trans
        (card_even_normalizer_order_twenty_three_perm_twenty_four_dvd C hC)
    exact (by decide : ¬ 46 ∣ 253) (hM ▸ hd)
  have hprod := Subgroup.card_ker_mul_card_range t
  rw [htr, hG] at hprod
  exact show Nat.card t.ker = 552 by omega

private theorem order_twenty_three_automorphism_trivial {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 24) (a : MulAut N) (ha : a ^ 23 = 1) : a = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 23 (MulAut N) := default
  have hcap : Nat.card S ≤ 1 := by
    apply (card_sylow_mulAut_le_prod_linear_of_not_dvd_card (by rw [hN]; decide) S).trans
    rw [hN]
    decide +kernel
  have hnot : ¬ 23 ∣ Nat.card (MulAut N) := by
    intro h
    exact (by decide : ¬ 23 ≤ 1)
      ((Nat.le_of_dvd Nat.card_pos (S.dvd_card_of_dvd_card h)).trans hcap)
  have hd : orderOf a ∣ 23 := orderOf_dvd_iff_pow_eq_one.mpr ha
  rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hd with ha | ha
  · exact orderOf_eq_one_iff.mp ha
  · exact (hnot (ha ▸ orderOf_dvd_natCard a)).elim

private theorem order552_has_normal_twenty_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 552) : ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let P : Sylow 23 G := default
  have hP : Nat.card P = 23 ∧ P.index = 24 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) hG (by decide)
  have hd : Nat.card (Sylow 23 G) ∣ 24 := hP.2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 23 G
  change Nat.card (Sylow 23 G) % 23 = 1 % 23 at hm
  have hle := Nat.le_of_dvd (by decide : 0 < 24) hd
  have hcases : Nat.card (Sylow 23 G) = 1 ∨ Nat.card (Sylow 23 G) = 24 := by omega
  rcases hcases with h | h
  · let : Subsingleton (Sylow 23 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨P, P.normal_of_subsingleton, hP.1⟩
  let H := Subgroup.normalizer (P : Set G)
  have hidx : H.index = 24 := P.card_eq_index_normalizer.symm.trans h
  have hH := H.card_mul_index
  rw [hidx, hG] at hH
  have hEq : (P : Subgroup G) = H :=
    Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hP.1]; omega)
  let : IsCyclic P := isCyclic_of_prime_card hP.1
  have hcent : H ≤ Subgroup.centralizer (P : Set G) := by
    rw [← hEq]
    exact Subgroup.le_centralizer (H := (P : Subgroup G))
  let N := (MonoidHom.transferSylow P hcent).ker
  have hcomp : N.IsComplement' (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hcent
  have hN : Nat.card N = 24 := hcomp.index_eq_card.symm.trans hP.2
  have hpN : (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) :=
    N.normalizer_eq_top ▸ le_top
  let f := N.normalizerMonoidHom.comp (Subgroup.inclusion hpN)
  have hpc : (P : Subgroup G) ≤ Subgroup.centralizer (N : Set G) := by
    intro x hx
    have hxpow : (⟨x, hx⟩ : P) ^ 23 = 1 := by
      have hpw := pow_card_eq_one' (x := (⟨x, hx⟩ : P))
      change (⟨x, hx⟩ : P) ^ Nat.card (P : Subgroup G) = 1 at hpw
      simpa only [hP.1] using hpw
    have hy : f ⟨x, hx⟩ = 1 := order_twenty_three_automorphism_trivial hN _ (by
      rw [← map_pow, hxpow, map_one])
    have hker : (⟨x, hpN hx⟩ : Subgroup.normalizer (N : Set G)) ∈ N.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr hy
    rw [Subgroup.normalizerMonoidHom_ker] at hker
    exact hker
  have hn : N ≤ Subgroup.normalizer (P : Set G) :=
    (Subgroup.le_centralizer_iff.mp hpc).trans (Subgroup.centralizer_le_normalizer _)
  have hnP : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hn Subgroup.le_normalizer))
  exact ⟨P, hnP, hP.1⟩

private theorem exists_normal_twenty_three_of_order46_normal {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 46) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let P : Sylow 23 K := default
  have hP : Nat.card P = 23 ∧ P.index = 2 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2) hK (by decide)
  have hd : Nat.card (Sylow 23 K) ∣ 2 := hP.2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 23 K
  have hs : Nat.card (Sylow 23 K) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · rw [h] at hm
      exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 23]) hm).elim
  let : Subsingleton (Sylow 23 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

/-- Every group of order 1104 has a normal subgroup of order twenty-three. -/
theorem order1104_has_normal_twenty_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1104) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 23 := by
  classical
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let P : Sylow 23 G := default
  have hP (Q : Sylow 23 G) : Nat.card Q = 23 ∧ Q.index = 48 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 48) hG (by decide)
  have hd : Nat.card (Sylow 23 G) ∣ 48 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 49, (d : ℕ) ∣ 48 → (d : ℕ) ≡ 1 [MOD 23] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 24 := by decide +kernel
  have hc : Nat.card (Sylow 23 G) = 1 ∨ Nat.card (Sylow 23 G) = 24 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 23 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 23 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let v := MulAction.toPermHom G (Sylow 23 G)
  have hle : v.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Equiv.Perm (Sylow 23 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hM : Nat.card (Subgroup.normalizer (P : Set G)) = 46 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hkd : Nat.card v.ker ∣ 46 := hM ▸ Subgroup.card_dvd_of_le hle
  have hkprime : ¬ 23 ∣ Nat.card v.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hkd' : Nat.card v.ker ∣ 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)).mpr hkprime).symm.dvd_of_dvd_mul_left
      (show Nat.card v.ker ∣ 23 * 2 from hkd)
  rcases (Nat.dvd_prime Nat.prime_two).mp hkd' with hk | hk
  · let e : Sylow 23 G ≃ Fin 24 := (Finite.equivFin _).trans (finCongr hc)
    let f := e.permCongrHom.toMonoidHom.comp v
    have hv : Function.Injective v :=
      (MonoidHom.ker_eq_bot_iff v).mp (v.ker.eq_bot_of_card_eq hk)
    have hf : Function.Injective f := e.permCongrHom.injective.comp hv
    let t := Perm.sign.comp f
    have ht : Nat.card t.ker = 552 := sign_kernel_card_of_faithful_order1104_action hG P (hP P).1 hM f hf
    obtain ⟨R, hR, hRc⟩ := order552_has_normal_twenty_three ht
    let T : Sylow 23 t.ker := Sylow.ofCard R (by rw [hRc, ht]; decide +kernel)
    let : R.Characteristic := T.characteristic_of_normal hR
    exact ⟨R.map t.ker.subtype, inferInstance,
      (Subgroup.card_map_of_injective t.ker.subtype_injective).trans hRc⟩
  · let q := QuotientGroup.mk' v.ker
    have hQ : Nat.card (G ⧸ v.ker) = 552 := by
      have h := v.ker.card_mul_index
      rw [v.ker.index_eq_card, hk, hG] at h
      omega
    obtain ⟨R, hR, hRc⟩ := order552_has_normal_twenty_three hQ
    let : R.Normal := hR
    let K := R.comap q
    have hKi : K.index = 24 := by
      rw [R.index_comap_of_surjective (QuotientGroup.mk'_surjective _), R.index_eq_card_div, hQ, hRc]
    have hK : Nat.card K = 46 := by
      have h := K.card_mul_index
      rw [hKi, hG] at h
      omega
    exact exists_normal_twenty_three_of_order46_normal K hK

private theorem card_order_forty_eight_actions_on_twenty_three_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 48) :
    Nat.card (Q →* MulAut (CyclicPrime 23)) ≤ 16 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A : Sylow 3 Q := default
  have hA : Nat.card A = 3 ∧ A.index = 16 :=
    sylow_card_index_of_card_eq_prime_pow_mul A (a := 1) (k := 16) hQ (by decide)
  exact (card_actions_on_prime_le_index_of_coprime 23 (A : Subgroup Q)
    (by rw [hA.1]; decide)).trans_eq hA.2

/-- There are at most 1008 group classes at order 1104. -/
theorem g_one_thousand_one_hundred_four_le : g 1104 ≤ 1008 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1104} ⊆
      classesWith (HasNormalPrime 23) 1104 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, order1104_has_normal_twenty_three hG⟩, rfl⟩
  calc
    _ ≤ gWith (HasNormalPrime 23) 1104 :=
      Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ 16 * g 48 := normal_prime_classes_le_of_actions_le 23 48 16 (by decide)
      card_order_forty_eight_actions_on_twenty_three_le
    _ ≤ _ := Nat.mul_le_mul_left _ g_forty_eight_le_sixty_three

end Erdos1160

/-- info: 'Erdos1160.order1104_has_normal_twenty_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1104_has_normal_twenty_three

/-- info: 'Erdos1160.g_one_thousand_one_hundred_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_one_hundred_four_le
