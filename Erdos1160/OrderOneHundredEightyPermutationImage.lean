module

public import Erdos1160.OrderNinety
public import Erdos1160.OrderSixtySimpleOrNormalFive
public import Erdos1160.SimpleOrderSixty
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Permutation images of groups of order one hundred eighty

A subgroup of the symmetric group on six letters with order divisible by
thirty cannot have a normal subgroup of order five. The sign map excludes
order one hundred eighty. An image of order sixty is therefore simple.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private abbrev SymmetricSix := Perm (Fin 6)

private theorem card_centralizer_order_five_perm_six (x : SymmetricSix)
    (hx : orderOf x = 5) : Nat.card (Subgroup.centralizer ({x} : Set SymmetricSix)) = 5 := by
  have hcycle := Perm.isCycle_of_prime_order' (σ := x) (hx.symm ▸ Nat.prime_five) (by
    rw [hx, Fintype.card_fin]
    decide)
  have htype : x.cycleType = {5} := by
    rw [hcycle.cycleType, ← hcycle.orderOf, hx]
  rw [Perm.nat_card_centralizer, htype, Fintype.card_fin]
  decide

private theorem card_normalizer_order_five_perm_six_le (C : Subgroup SymmetricSix)
    (hC : Nat.card C = 5) : Nat.card (Subgroup.normalizer (C : Set SymmetricSix)) ≤ 20 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 5 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : SymmetricSix) = 5 := (Subgroup.orderOf_coe x).trans hx
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ≤ 5 := by
    change Nat.card C.normalizerMonoidHom.ker ≤ 5
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set SymmetricSix))).toEquiv]
    exact (Subgroup.card_le_of_le (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property))).trans_eq
      (card_centralizer_order_five_perm_six (x : SymmetricSix) hx')
  have hAut : Nat.card (MulAut C) = 4 := by rw [IsCyclic.card_mulAut, hC]; decide
  have hrange : Nat.card f.range ≤ 4 :=
    (Subgroup.card_le_of_le (show f.range ≤ ⊤ from le_top)).trans_eq
      ((Subgroup.card_top (G := MulAut C)).trans hAut)
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_le_mul hker hrange

private theorem no_normal_five_of_card_gt_twenty (H : Subgroup SymmetricSix)
    (hH : 20 < Nat.card H) : ¬ (∃ P : Subgroup H, P.Normal ∧ Nat.card P = 5) := by
  rintro ⟨P, hPnormal, hP⟩
  let : P.Normal := hPnormal
  let C := P.map H.subtype
  have hC : Nat.card C = 5 := (Subgroup.card_map_of_injective H.subtype_injective).trans hP
  have hle : H ≤ Subgroup.normalizer (C : Set SymmetricSix) := by
    have hi := Subgroup.le_normalizer_map (H := P) H.subtype
    simpa only [P.normalizer_eq_top, Subgroup.map_top, Subgroup.range_subtype] using hi
  exact not_le_of_gt hH ((Subgroup.card_le_of_le hle).trans (card_normalizer_order_five_perm_six_le C hC))

private theorem not_card_subgroup_perm_six_eq_one_hundred_eighty (H : Subgroup SymmetricSix)
    (hH : Nat.card H = 180) : False := by
  let f : H →* ℤˣ := Perm.sign.comp H.subtype
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hH] at hprod
  have hR : Nat.card f.range = 1 ∨ Nat.card f.range = 2 := by
    have hpos : 0 < Nat.card f.range := Nat.card_pos
    have hup := Subgroup.card_le_of_le (show f.range ≤ ⊤ from le_top)
    rw [Subgroup.card_top, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at hup
    omega
  rcases hR with hc | hc
  · rw [hc, mul_one] at hprod
    have he : f.ker = ⊤ := f.ker.eq_top_of_card_eq (hprod.trans hH.symm)
    have hle : H ≤ alternatingGroup (Fin 6) := by
      intro s hs
      have hmem : (⟨s, hs⟩ : H) ∈ f.ker := he.symm ▸ Subgroup.mem_top _
      exact Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hmem)
    let K := H.subgroupOf (alternatingGroup (Fin 6))
    have hK : Nat.card K = 180 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hH
    have hAlt : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    have hidx : K.index = 2 := by
      have hi := K.card_mul_index
      rw [hK, hAlt] at hi
      omega
    let : K.Normal := Subgroup.normal_of_index_eq_two hidx
    let : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
    · rw [h, Subgroup.card_bot] at hK
      contradiction
    · rw [h, Subgroup.card_top, hAlt] at hK
      contradiction
  · rw [hc] at hprod
    have hk : Nat.card f.ker = 90 := by omega
    obtain ⟨P, hPnormal, hP⟩ := exists_normal_five_of_card_ninety hk
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let Q : Sylow 5 f.ker := Sylow.ofCard P (by rw [hP, hk]; decide +kernel)
    let : P.Characteristic := Q.characteristic_of_normal hPnormal
    exact no_normal_five_of_card_gt_twenty H (by omega)
      ⟨P.map f.ker.subtype, inferInstance, (Subgroup.card_map_of_injective f.ker.subtype_injective).trans hP⟩

/-- Among subgroups of the symmetric group on six letters of the listed orders,
only the alternating group on five letters can occur. -/
theorem mulEquiv_alternating_five_of_perm_six_image
    (H : Subgroup (Perm (Fin 6)))
    (hH : Nat.card H = 180 ∨ Nat.card H = 90 ∨ Nat.card H = 60 ∨ Nat.card H = 30) :
    Nat.card H = 60 ∧ Nonempty (H ≃* alternatingGroup (Fin 5)) := by
  rcases hH with h | h | h | h
  · exact (not_card_subgroup_perm_six_eq_one_hundred_eighty H h).elim
  · exact (no_normal_five_of_card_gt_twenty H (h.symm ▸ (by decide : 20 < 90)) (exists_normal_five_of_card_ninety h)).elim
  · let : IsSimpleGroup H := isSimpleGroup_of_no_normal_five_of_card_sixty h
      (no_normal_five_of_card_gt_twenty H (h.symm ▸ (by decide : 20 < 60)))
    exact ⟨h, mulEquiv_alternating_five_of_simple_sixty h⟩
  · exact (no_normal_five_of_card_gt_twenty H (h.symm ▸ (by decide : 20 < 30)) (exists_normal_five_of_card_thirty h)).elim

/--
info: 'Erdos1160.mulEquiv_alternating_five_of_perm_six_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulEquiv_alternating_five_of_perm_six_image

end Erdos1160
