module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Transfer

import Mathlib.GroupTheory.Perm.Sign

/-!
# Transfer to a normal Hall subgroup of order 351

A cyclic Sylow two subgroup gives a normal complement. An index-two
subgroup also has a normal odd complement, which is characteristic.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem odd_complement_characteristic {K P : Type*} [Group K] [Finite K]
    [Group P] [Finite P] (f : K →* P) (hP : Nat.card P = 2) (hT : Nat.card f.ker = 351) :
    f.ker.Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  rintro _ ⟨x, hx, rfl⟩
  apply MonoidHom.mem_ker.mpr
  have h₁ : orderOf (f (e x)) ∣ 2 := hP ▸ orderOf_dvd_natCard (f (e x))
  have h₂ : orderOf x ∣ 351 := hT ▸ f.ker.orderOf_dvd_natCard hx
  have h₃ := (orderOf_map_dvd f (e x)).trans
    ((orderOf_injective e.toMonoidHom e.injective x).symm ▸ h₂)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 351) h₁ h₃)

/-- At order 1404, a cyclic Sylow two subgroup has a normal complement of order 351. -/
theorem order1404_normal_odd_hall_of_cyclic_sylow_two {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (hG : Nat.card G = 1404) (P : Sylow 2 G) (hc : IsCyclic P) :
    ∃ T : Subgroup G, T.Normal ∧ Nat.card T = 351 := by
  have hIndex : P.index = 351 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hG (by decide)).2
  have hMin : (Nat.card G).minFac = 2 := by rw [hG]; decide +kernel
  let T := (MonoidHom.transferSylow P (hc.normalizer_le_centralizer hMin)).ker
  have hT : T.IsComplement' (P : Subgroup G) := hc.isComplement' hMin
  exact ⟨T, inferInstance, hT.index_eq_card.symm.trans hIndex⟩

private theorem order1404_normal_odd_hall_of_normal_order702 {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 702) :
    ∃ T : Subgroup G, T.Normal ∧ Nat.card T = 351 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 K := default
  obtain ⟨hP, hIndex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 351) hK (by decide)
  have hc : IsCyclic P := isCyclic_of_prime_card (hP.trans (pow_one 2))
  have hMin : (Nat.card K).minFac = 2 := by rw [hK]; decide +kernel
  let f := MonoidHom.transferSylow P (hc.normalizer_le_centralizer hMin)
  have hT : f.ker.IsComplement' (P : Subgroup K) := hc.isComplement' hMin
  have hCard : Nat.card f.ker = 351 := hT.index_eq_card.symm.trans hIndex
  let : f.ker.Characteristic := odd_complement_characteristic f (hP.trans (pow_one 2)) hCard
  exact ⟨f.ker.map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hCard⟩

/-- An odd permutation in a representation gives a normal Hall subgroup of order 351. -/
theorem order1404_normal_odd_hall_of_odd_image {G X : Type*} [Group G] [Finite G]
    [Fintype X] [DecidableEq X] (hG : Nat.card G = 1404) (f : G →* Perm X)
    {x : G} (hx : Perm.sign (f x) = -1) :
    ∃ T : Subgroup G, T.Normal ∧ Nat.card T = 351 := by
  let s := Perm.sign.comp f
  have hs : Function.Surjective s := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one s).trans ha.symm⟩
    · exact ⟨x, hx.trans ha.symm⟩
  let K := s.ker
  have hidx : K.index = 2 := by
    change s.ker.index = 2
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have hK : Nat.card K = 702 := by
    have h := K.card_mul_index
    rw [hidx, hG] at h
    omega
  exact order1404_normal_odd_hall_of_normal_order702 K hK

end Erdos1160

/-- info: 'Erdos1160.order1404_normal_odd_hall_of_cyclic_sylow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1404_normal_odd_hall_of_cyclic_sylow_two

/-- info: 'Erdos1160.order1404_normal_odd_hall_of_odd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1404_normal_odd_hall_of_odd_image
