module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Sylow

/-!
# Normal odd subgroups in a Hall preimage centralizer
-/

@[expose] public section

namespace Erdos1160

open Subgroup

/-- The centralizer inside a normal preimage of odd prime-power index
has a normal subgroup containing its full odd part. -/
theorem exists_normal_odd_subgroup_of_dvd_card_preimage_centralizer
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime]
    (K W : Subgroup G) [K.Normal] [W.Normal] (hKW : K ≤ W)
    (hK : IsPGroup 2 K) (hidx : K.relIndex W = p ^ a) (hp2 : p ≠ 2)
    (hC : p ∣ Nat.card (W ⊓ centralizer (K : Set G) : Subgroup G)) :
    ∃ L : Subgroup G, L.Normal ∧ L ≤ W ⊓ centralizer (K : Set G) ∧
      p ∣ Nat.card L ∧ Nat.card L ∣ p ^ a := by
  let C : Subgroup G := W ⊓ centralizer (K : Set G)
  let : C.Normal := inferInstanceAs (W ⊓ centralizer (K : Set G) : Subgroup G).Normal
  let J : Subgroup C := K.subgroupOf C
  let : J.Normal := (inferInstance : K.Normal).subgroupOf C
  have hJcenter : J ≤ center C := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact ((mem_centralizer_iff.mp y.property.2) (x : G) hx).symm
  let j : J →* K := (C.subtype.comp J.subtype).codRestrict K fun x => x.property
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun u : K => (u : G)) h))
  have hJ : IsPGroup 2 J := hK.of_injective j hj
  have hJdiv : J.index ∣ p ^ a := by
    have hprod := relIndex_mul_relIndex K (K ⊔ C) W le_sup_left (sup_le hKW inf_le_left)
    rw [relIndex_sup_left, hidx] at hprod
    exact dvd_of_mul_right_eq _ hprod
  have hp : p.Prime := Fact.out
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hJdiv
  obtain ⟨c, hc⟩ := hJ.exists_card_eq
  have hcop : (Nat.card J).Coprime J.index := by
    rw [hc, hb]
    exact ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_left c).pow_right b
  obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hTcard : Nat.card T = J.index := hT.symm.index_eq_card.symm
  have hTp : IsPGroup p T := IsPGroup.of_card (hTcard.trans hb)
  have hTindex : ¬ p ∣ T.index := by
    rw [hT.index_eq_card, hc]
    exact fun h => hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  have hTn : T.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    rw [eq_top_iff, ← hT.sup_eq_top]
    exact sup_le (hJcenter.trans (center_le_normalizer _)) le_normalizer
  let P : Sylow p C := hTp.toSylow hTindex
  let : T.Characteristic := P.characteristic_of_normal hTn
  let L := T.map C.subtype
  have hLcard : Nat.card L = Nat.card T := card_map_of_injective C.subtype_injective
  have hPdiv : p ∣ Nat.card P := P.dvd_card_of_dvd_card hC
  have hLle : L ≤ C := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  exact ⟨L, inferInstance, hLle, hLcard.symm ▸ hPdiv, hLcard.symm ▸ (hTcard.symm ▸ hJdiv)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normal_odd_subgroup_of_dvd_card_preimage_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_subgroup_of_dvd_card_preimage_centralizer
