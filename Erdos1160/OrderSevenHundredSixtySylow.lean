module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Sylow nineteen action at order 760

Twenty Sylow nineteen subgroups give a permutation action whose kernel has
order one or two. An even permutation image cannot contain a normalizer
of order thirty-eight. In each case a normal section of order 380
provides the normal Sylow subgroup.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private def nineteenCycle : Perm (Fin 20) := Fin.cycleRange 18

private def nineteenReversal : Perm (Fin 20) := swap 1 18 * swap 2 17 * swap 3 16 *
  swap 4 15 * swap 5 14 * swap 6 13 * swap 7 12 * swap 8 11 * swap 9 10

private theorem nineteenCycle_order : orderOf nineteenCycle = 19 := by
  let : Fact (Nat.Prime 19) := ⟨(by decide : Nat.Prime 19)⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem nineteenReversal_conj : nineteenReversal * nineteenCycle * nineteenReversal⁻¹ = nineteenCycle⁻¹ := by
  apply Perm.ext
  decide +kernel

private theorem nineteenReversal_sign : Perm.sign nineteenReversal = -1 := by
  simp [nineteenReversal, map_mul]

private theorem cycleType_order_nineteen (x : Perm (Fin 20)) (hx : orderOf x = 19) : x.cycleType = {19} := by
  have hcycle := Perm.isCycle_of_prime_order' (σ := x) (hx.symm ▸ (by decide : Nat.Prime 19)) (by
    rw [hx, Fintype.card_fin]
    decide)
  rw [hcycle.cycleType, ← hcycle.orderOf, hx]

/-- The normalizer of an order-nineteen subgroup on twenty letters contains an odd permutation. -/
private theorem exists_odd_mem_normalizer_order_nineteen_perm_twenty (C : Subgroup (Perm (Fin 20)))
    (hC : Nat.card C = 19) : ∃ r : Perm (Fin 20), r ∈ Subgroup.normalizer (C : Set (Perm (Fin 20))) ∧
      Perm.sign r = -1 := by
  let : Fact (Nat.Prime 19) := ⟨(by decide : Nat.Prime 19)⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 19 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Perm (Fin 20)) = 19 := (Subgroup.orderOf_coe x).trans hx
  have hgen : Subgroup.zpowers (x : Perm (Fin 20)) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property) <| by
      rw [Nat.card_zpowers, hx', hC]
  have hconj : IsConj nineteenCycle (x : Perm (Fin 20)) := Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_nineteen nineteenCycle nineteenCycle_order).trans (cycleType_order_nineteen _ hx').symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hu' : (MulAut.conj u) nineteenCycle = (x : Perm (Fin 20)) := hu
  let r := (MulAut.conj u) nineteenReversal
  have hrx : r * (x : Perm (Fin 20)) * r⁻¹ = (x : Perm (Fin 20))⁻¹ := by
    simpa only [map_mul, map_inv, r, hu'] using congrArg (MulAut.conj u) nineteenReversal_conj
  refine ⟨r, ?_, ?_⟩
  · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [← hgen, MonoidHom.map_zpowers]
    change Subgroup.zpowers (r * (x : Perm (Fin 20)) * r⁻¹) = Subgroup.zpowers (x : Perm (Fin 20))
    rw [hrx, Subgroup.zpowers_inv]
  · simp [r, MulAut.conj_apply, nineteenReversal_sign, mul_assoc]

private abbrev Ambient := Perm (Fin 20)

private theorem card_normalizer_order_nineteen_perm_twenty_dvd (C : Subgroup Ambient)
    (hC : Nat.card C = 19) : Nat.card (Subgroup.normalizer (C : Set Ambient)) ∣ 342 := by
  let : Fact (Nat.Prime 19) := ⟨(by decide : Nat.Prime 19)⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 19 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Ambient) = 19 := (Subgroup.orderOf_coe x).trans hx
  have htype := cycleType_order_nineteen (x : Ambient) hx'
  have hcentralizer : Nat.card (Subgroup.centralizer ({(x : Ambient)} : Set Ambient)) = 19 := by
    rw [Perm.nat_card_centralizer, htype, Fintype.card_fin]
    decide
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ∣ 19 := by
    change Nat.card C.normalizerMonoidHom.ker ∣ 19
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    exact hcentralizer ▸ Subgroup.card_dvd_of_le
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property))
  have haut : Nat.card (MulAut C) = 18 := by rw [IsCyclic.card_mulAut, hC]; decide
  have hrange : Nat.card f.range ∣ 18 := haut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_dvd_mul hker hrange

private theorem card_even_normalizer_order_nineteen_perm_twenty_dvd (C : Subgroup Ambient)
    (hC : Nat.card C = 19) :
    Nat.card (Perm.sign.comp (Subgroup.normalizer (C : Set Ambient)).subtype).ker ∣ 171 := by
  let N := Subgroup.normalizer (C : Set Ambient)
  let s := Perm.sign.comp N.subtype
  obtain ⟨r, hr, hsign⟩ := exists_odd_mem_normalizer_order_nineteen_perm_twenty C hC
  have hs : Function.Surjective s := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one s).trans ha.symm⟩
    · exact ⟨⟨r, hr⟩, hsign.trans ha.symm⟩
  have htwo : Nat.card s.range = 2 := by
    rw [MonoidHom.range_eq_top.mpr hs, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hN := card_normalizer_order_nineteen_perm_twenty_dvd C hC
  change Nat.card N ∣ 342 at hN
  rw [← Subgroup.card_ker_mul_card_range s, htwo] at hN
  exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hN

private theorem sign_kernel_card_of_faithful_order760_action {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 19)]
    (hG : Nat.card G = 760) (P : Sylow 19 G) (hP : Nat.card P = 19)
    (hM : Nat.card (Subgroup.normalizer (P : Set G)) = 38)
    (f : G →* Ambient) (hf : Function.Injective f) :
    Nat.card (Perm.sign.comp f).ker = 380 := by
  let C := (P : Subgroup G).map f
  let M := Subgroup.normalizer (P : Set G)
  let N := Subgroup.normalizer (C : Set Ambient)
  let s := Perm.sign.comp N.subtype
  let t := Perm.sign.comp f
  have hC : Nat.card C = 19 := (Subgroup.card_map_of_injective hf).trans hP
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
    have hd : Nat.card M ∣ 171 :=
      (Subgroup.card_dvd_of_injective w hw).trans
        (card_even_normalizer_order_nineteen_perm_twenty_dvd C hC)
    exact (by decide : ¬ 38 ∣ 171) (hM ▸ hd)
  have hprod := Subgroup.card_ker_mul_card_range t
  rw [htr, hG] at hprod
  exact show Nat.card t.ker = 380 by omega

private theorem exists_normal_nineteen_of_order38_normal {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 38) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 19 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 K := default
  have hP : Nat.card P = 19 ∧ P.index = 2 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2) hK (by decide)
  have hd : Nat.card (Sylow 19 K) ∣ 2 := hP.2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 19 K
  have hs : Nat.card (Sylow 19 K) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · rw [h] at hm
      exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 19]) hm).elim
  let : Subsingleton (Sylow 19 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

/-- Normal Sylow nineteen subgroups at order 380 force normal Sylow nineteen
subgroups at order 760. -/
theorem order760_has_normal_nineteen.{u}
    (h380 : ∀ {H : Type u} [Group H] [Finite H], Nat.card H = 380 →
      ∃ R : Subgroup H, R.Normal ∧ Nat.card R = 19)
    {G : Type u} [Group G] [Finite G] (hG : Nat.card G = 760) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 19 := by
  classical
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  have hP (Q : Sylow 19 G) : Nat.card Q = 19 ∧ Q.index = 40 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 40) hG (by decide)
  have hd : Nat.card (Sylow 19 G) ∣ 40 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 41, (d : ℕ) ∣ 40 → (d : ℕ) ≡ 1 [MOD 19] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 20 := by decide +kernel
  have hc : Nat.card (Sylow 19 G) = 1 ∨ Nat.card (Sylow 19 G) = 20 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 19 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 19 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let v := MulAction.toPermHom G (Sylow 19 G)
  have hle : v.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Equiv.Perm (Sylow 19 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hM : Nat.card (Subgroup.normalizer (P : Set G)) = 38 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hkd : Nat.card v.ker ∣ 38 := hM ▸ Subgroup.card_dvd_of_le hle
  have hkprime : ¬ 19 ∣ Nat.card v.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hkd' : Nat.card v.ker ∣ 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr hkprime).symm.dvd_of_dvd_mul_left
      (show Nat.card v.ker ∣ 19 * 2 from hkd)
  rcases (Nat.dvd_prime Nat.prime_two).mp hkd' with hk | hk
  · let e : Sylow 19 G ≃ Fin 20 := (Finite.equivFin _).trans (finCongr hc)
    let f := e.permCongrHom.toMonoidHom.comp v
    have hv : Function.Injective v :=
      (MonoidHom.ker_eq_bot_iff v).mp (v.ker.eq_bot_of_card_eq hk)
    have hf : Function.Injective f := e.permCongrHom.injective.comp hv
    let t := Perm.sign.comp f
    have ht : Nat.card t.ker = 380 := sign_kernel_card_of_faithful_order760_action hG P (hP P).1 hM f hf
    obtain ⟨R, hR, hRc⟩ := h380 ht
    let T : Sylow 19 t.ker := Sylow.ofCard R (by rw [hRc, ht]; decide +kernel)
    let : R.Characteristic := T.characteristic_of_normal hR
    exact ⟨R.map t.ker.subtype, inferInstance,
      (Subgroup.card_map_of_injective t.ker.subtype_injective).trans hRc⟩
  · let q := QuotientGroup.mk' v.ker
    have hQ : Nat.card (G ⧸ v.ker) = 380 := by
      have h := v.ker.card_mul_index
      rw [v.ker.index_eq_card, hk, hG] at h
      omega
    obtain ⟨R, hR, hRc⟩ := h380 hQ
    let : R.Normal := hR
    let K := R.comap q
    have hKi : K.index = 20 := by
      rw [R.index_comap_of_surjective (QuotientGroup.mk'_surjective _), R.index_eq_card_div, hQ, hRc]
    have hK : Nat.card K = 38 := by
      have h := K.card_mul_index
      rw [hKi, hG] at h
      omega
    exact exists_normal_nineteen_of_order38_normal K hK

end Erdos1160

/-- info: 'Erdos1160.order760_has_normal_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order760_has_normal_nineteen
