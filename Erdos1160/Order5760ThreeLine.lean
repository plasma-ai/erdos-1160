module

public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.Order1040SimpleSylow
import Erdos1160.OrderFortyEightNormalTwoSubgroup

@[expose] public section

open Subgroup

namespace Erdos1160

theorem exists_three_line_of_simple_order5760_ninety_six_fives {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hG : Nat.card G = 5760)
    (hn : Nat.card (Sylow 5 G) = 96) (P : Sylow 5 G) :
    ∃ L : Subgroup G, Nat.card L = 3 ∧ L ≤ centralizer (P : Set G) ∧
      normalizer (P : Set G) ≤ normalizer (L : Set G) ∧ (normalizer (L : Set G)).index = 16 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 60 := by
    have h := N.card_mul_index
    change Nat.card N * (normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hn, hG] at h
    omega
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1152) hG (by decide)).1
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  let f := P.toSubgroup.normalizerMonoidHom
  let C := f.ker
  have ha : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hD : Nat.card f.range ∣ 4 := ha ▸ f.range.card_subgroup_dvd_card
  have hf : f.range ≠ ⊥ := by
    intro he
    have hk := f.ker_eq_top_iff.mpr (f.range_eq_bot_iff.mp he)
    apply order1040_sylow_normalizer_not_le_centralizer P hP
      (order1040_sylow_proper P (by rw [hP, hG]; decide))
    intro g hg
    have hh : (⟨g, hg⟩ : N) ∈ f.ker := hk.symm ▸ mem_top _
    rwa [show f.ker = (centralizer (P : Set G)).subgroupOf N from
      Subgroup.normalizerMonoidHom_ker _] at hh
  have hne : Nat.card f.range ≠ 1 := fun h => hf (f.range.eq_bot_of_card_eq h)
  have hc := Subgroup.card_ker_mul_card_range f
  change Nat.card C * Nat.card f.range = Nat.card N at hc
  rw [hN] at hc
  have hC : Nat.card C = 15 ∨ Nat.card C = 30 := by
    have hh : ∀ k : Fin 5, k.val ∣ 4 → k.val ≠ 1 → k.val = 2 ∨ k.val = 4 := by decide
    rcases hh ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hD)⟩ hD hne with h | h <;>
      dsimp only at h <;> rw [h] at hc <;> omega
  let R : Sylow 3 C := default
  have hR : Nat.card R = 3 := by
    rcases hC with h | h
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 5) h (by decide)).1
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 10) h (by decide)).1
  have hc_mem (a : N) : a ∈ C ↔ a.val ∈ centralizer (P : Set G) := by
    change a ∈ P.toSubgroup.normalizerMonoidHom.ker ↔ _
    rw [Subgroup.normalizerMonoidHom_ker]; rfl
  let j (a : P) : C := ⟨⟨a.val, le_normalizer a.property⟩,
    (hc_mem _).mpr (Subgroup.le_centralizer P.toSubgroup a.property)⟩
  let k : P →* normalizer (R : Set C) := {
    toFun := fun a => ⟨j a, center_le_normalizer _ (mem_center_iff.mpr fun b =>
      Subtype.ext (Subtype.ext (((hc_mem b.val).mp b.property) a.val a.property).symm))⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hk : Function.Injective k := fun _ _ he =>
    Subtype.ext (congrArg (fun b : normalizer (R : Set C) => b.val.val.val) he)
  have h5 := Subgroup.card_dvd_of_injective k hk
  rw [hP] at h5
  have h3 := card_dvd_of_le (show R.toSubgroup ≤ normalizer (R : Set C) from le_normalizer)
  rw [hR] at h3
  have h15 : 15 ∣ Nat.card (normalizer (R : Set C)) := Nat.lcm_dvd h3 h5
  have hr := (normalizer (R : Set C)).card_mul_index
  rw [← R.card_eq_index_normalizer] at hr
  have hmod := card_sylow_modEq_one 3 C
  change Nat.card (Sylow 3 C) % 3 = 1 at hmod
  have hsmall : Nat.card (Sylow 3 C) ≤ 2 := by
    have hb := Nat.mul_le_mul_right (Nat.card (Sylow 3 C))
      (Nat.le_of_dvd (Nat.card_pos (α := normalizer (R : Set C))) h15)
    rw [hr] at hb
    omega
  let : Subsingleton (Sylow 3 C) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : R.toSubgroup.Characteristic := R.characteristic_of_subsingleton
  let D := R.toSubgroup.map C.subtype
  let : D.Normal := inferInstance
  let L := D.map N.subtype
  have hL : Nat.card L = 3 :=
    (card_map_of_injective N.subtype_injective).trans ((card_map_of_injective C.subtype_injective).trans hR)
  have hLC : L ≤ centralizer (P : Set G) := by
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact (hc_mem y.val).mp y.property
  let H := normalizer (L : Set G)
  have hNH : N ≤ H := by
    have h := D.le_normalizer_map N.subtype
    rw [D.normalizer_eq_top, ← MonoidHom.range_eq_map, N.range_subtype] at h
    exact h
  have hH : H ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hb | ht
    · rw [hb, card_bot] at hL
      contradiction
    · rw [ht, card_top, hG] at hL
      contradiction
  have hp3 : IsPGroup 3 L := IsPGroup.of_card (n := 1) (by simpa using hL)
  obtain ⟨T, hLT⟩ := hp3.exists_le_sylow
  have hT : Nat.card T = 3 ^ 2 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 640) hG (by decide)).1
  let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq hT
  have hTH : T.toSubgroup ≤ H := by
    apply (le_centralizer_iff.mp (show L ≤ centralizer (T : Set G) from
      hLT.trans (Subgroup.le_centralizer T.toSubgroup))).trans (centralizer_le_normalizer _)
  have h9 : 9 ∣ Nat.card H := by
    change 3 ^ 2 ∣ Nat.card H
    rw [← hT]
    exact card_dvd_of_le hTH
  let V := P.subtype (le_normalizer.trans hNH)
  have hV : normalizer (V : Set H) = N.subgroupOf H := by
    change normalizer (P.toSubgroup.subgroupOf H : Set H) = _
    rw [← subgroupOf_normalizer_eq (le_normalizer.trans hNH)]
    rfl
  have hv := (normalizer (V : Set H)).card_mul_index
  rw [← V.card_eq_index_normalizer, hV, Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv, hN] at hv
  have hh := H.card_mul_index
  rw [hG, ← hv] at hh
  have hvmod := card_sylow_modEq_one 5 H
  change Nat.card (Sylow 5 H) % 5 = 1 at hvmod
  have hbound : Nat.card (Sylow 5 H) ≤ 96 := by
    have := Nat.le_of_dvd (by decide : 0 < 5760) (show 60 * Nat.card (Sylow 5 H) ∣ 5760 from ⟨_, hh.symm⟩)
    omega
  have htest : ∀ k : Fin 97, k.val % 5 = 1 → 9 ∣ 60 * k.val → 60 * k.val ∣ 5760 →
      k.val = 6 ∨ k.val = 96 := by decide +kernel
  rw [← hv] at h9
  rcases htest ⟨Nat.card (Sylow 5 H), Nat.lt_succ_of_le hbound⟩ hvmod h9 ⟨_, hh.symm⟩ with h | h
  · dsimp only at h
    rw [h] at hh
    exact ⟨L, hL, hLC, hNH, show H.index = 16 by omega⟩
  · dsimp only at h
    rw [h] at hv
    exact (hH (H.eq_top_of_card_eq (hv.symm.trans hG.symm))).elim

end Erdos1160
