module

public import Erdos1160.Order840FifteenNormalizer
public import Erdos1160.SylowCore

import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The even normalizer of two seven-cycles

The permutation exchanging the two cycles is odd and commutes with their
product. The even normalizer therefore has half the order of the normalizer.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private abbrev Ambient := Perm (Fin 15)

private def twoSevenCycles : Ambient :=
  (swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6) *
  (swap 7 8 * swap 8 9 * swap 9 10 * swap 10 11 * swap 11 12 * swap 12 13)

private def swapSevenCycles : Ambient :=
  swap 0 7 * swap 1 8 * swap 2 9 * swap 3 10 * swap 4 11 * swap 5 12 * swap 6 13

private theorem swapSevenCycles_conj :
    swapSevenCycles * twoSevenCycles * swapSevenCycles⁻¹ = twoSevenCycles := by
  apply Perm.ext
  decide +kernel

private theorem swapSevenCycles_sign : Perm.sign swapSevenCycles = -1 := by
  simp only [swapSevenCycles, map_mul,
    Perm.sign_swap (by decide : (0 : Fin 15) ≠ 7),
    Perm.sign_swap (by decide : (1 : Fin 15) ≠ 8),
    Perm.sign_swap (by decide : (2 : Fin 15) ≠ 9),
    Perm.sign_swap (by decide : (3 : Fin 15) ≠ 10),
    Perm.sign_swap (by decide : (4 : Fin 15) ≠ 11),
    Perm.sign_swap (by decide : (5 : Fin 15) ≠ 12),
    Perm.sign_swap (by decide : (6 : Fin 15) ≠ 13)]
  decide

private theorem cycleType_order_seven_support_fourteen (s : Ambient)
    (hs : s ^ 7 = 1) (hsupport : s.support.card = 14) :
    s.cycleType = Multiset.replicate 2 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have ht := Perm.cycleType_of_pow_prime_eq_one hs
  have hsum := s.sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsupport] at hsum
  change s.cycleType.card * 7 = 14 at hsum
  have hsize : s.cycleType.card = 2 := by omega
  simpa only [hsize] using ht

private theorem exists_odd_mem_normalizer_two_seven_cycles (C : Subgroup Ambient)
    (s : Ambient) (hC : C = Subgroup.zpowers s) (hs : s ^ 7 = 1)
    (hsupport : s.support.card = 14) :
    ∃ r : Ambient, r ∈ Subgroup.normalizer (C : Set Ambient) ∧ Perm.sign r = -1 := by
  have hpow : twoSevenCycles ^ 7 = 1 := by
    apply Perm.ext
    decide +kernel
  have hsupp : twoSevenCycles.support.card = 14 := by decide +kernel
  have hconj : IsConj twoSevenCycles s := Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_seven_support_fourteen _ hpow hsupp).trans
      (cycleType_order_seven_support_fourteen _ hs hsupport).symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hu' : (MulAut.conj u) twoSevenCycles = s := hu
  let r := (MulAut.conj u) swapSevenCycles
  have hr : r * s * r⁻¹ = s := by
    simpa only [map_mul, map_inv, r, hu'] using
      congrArg (MulAut.conj u) swapSevenCycles_conj
  refine ⟨r, ?_, ?_⟩
  · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [hC, MonoidHom.map_zpowers]
    change Subgroup.zpowers (r * s * r⁻¹) = Subgroup.zpowers s
    rw [hr]
  · simp [r, MulAut.conj_apply, swapSevenCycles_sign, mul_assoc]

/-- The even normalizer of an order-seven permutation with two seven-cycles
has order dividing 294. -/
theorem card_even_normalizer_two_seven_cycles_dvd (C : Subgroup (Perm (Fin 15)))
    (s : Perm (Fin 15)) (hC : C = Subgroup.zpowers s) (hs : orderOf s = 7)
    (hsupport : s.support.card = 14) :
    Nat.card (Perm.sign.comp (Subgroup.normalizer (C : Set (Perm (Fin 15)))).subtype).ker ∣ 294 := by
  let N := Subgroup.normalizer (C : Set Ambient)
  let f := Perm.sign.comp N.subtype
  obtain ⟨r, hr, hsign⟩ := exists_odd_mem_normalizer_two_seven_cycles C s hC
    (hs ▸ pow_orderOf_eq_one s) hsupport
  have hf : Function.Surjective f := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one f).trans ha.symm⟩
    · exact ⟨⟨r, hr⟩, hsign.trans ha.symm⟩
  have htwo : Nat.card f.range = 2 := by
    rw [MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hN : Nat.card N ∣ 588 :=
    card_normalizer_two_seven_cycles_dvd (Fintype.card_fin 15) C s hC hs hsupport
  rw [← Subgroup.card_ker_mul_card_range f, htwo] at hN
  exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hN

/-- In a faithful even action on fifteen Sylow seven subgroups, the
stabilizer has order dividing 294. -/
theorem normalizer_seven_dvd_of_faithful_even_fifteen_sylows
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7) (e : Sylow 7 G ≃ Fin 15)
    (hinj : Function.Injective (MulAction.toPermHom G (Sylow 7 G)))
    (heven : ∀ z : G,
      Perm.sign ((e.permCongrHom.toMonoidHom.comp
        (MulAction.toPermHom G (Sylow 7 G))) z) = 1)
    (P : Sylow 7 G) : Nat.card (normalizer (P : Set G)) ∣ 294 := by
  classical
  let X := Sylow 7 G
  let u := MulAction.toPermHom G X
  let f := e.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.permCongrHom.injective.comp hinj
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP P])
  have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP P]
  have hfz : orderOf (f z) = 7 := (orderOf_injective f hf (z : G)).trans hz'
  have hfix : Function.fixedPoints (f z) = {e P} := by
    ext x
    obtain ⟨Q, rfl⟩ := e.surjective x
    rw [Function.mem_fixedPoints_iff, Set.mem_singleton_iff]
    change e.permCongr (u (z : G)) (e Q) = e Q ↔ e Q = e P
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    change e ((z : G) • Q) = e Q ↔ e Q = e P
    simp only [e.apply_eq_iff_eq]
    constructor
    · intro h
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzP]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
      have he := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at he
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (he.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hfixcard : Nat.card (Function.fixedPoints (f z)) = 1 := by rw [hfix]; simp
  have hsupport := support_card_fourteen_of_card_fixedPoints_one (Fintype.card_fin 15) (f z) hfixcard
  let C := (P : Subgroup G).map f
  have hC : C = zpowers (f z) :=
    (congrArg (Subgroup.map f) hzP.symm).trans (MonoidHom.map_zpowers f _)
  let M := normalizer (P : Set G)
  let N := normalizer (C : Set (Perm (Fin 15)))
  let s := Perm.sign.comp N.subtype
  have hle : M.map f ≤ N := Subgroup.le_normalizer_map f
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x => hle ⟨x, x.property, rfl⟩
  let w : M →* s.ker := v.codRestrict s.ker fun x =>
    MonoidHom.mem_ker.mpr (heven x)
  have hw : Function.Injective w := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact congrArg (fun x : s.ker => ((x : N) : Perm (Fin 15))) h
  exact (Subgroup.card_dvd_of_injective w hw).trans
    (card_even_normalizer_two_seven_cycles_dvd C (f z) hC hfz hsupport)

end Erdos1160

/-- info: 'Erdos1160.card_even_normalizer_two_seven_cycles_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_even_normalizer_two_seven_cycles_dvd

/-- info: 'Erdos1160.normalizer_seven_dvd_of_faithful_even_fifteen_sylows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normalizer_seven_dvd_of_faithful_even_fifteen_sylows
