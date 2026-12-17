module

public import Erdos1160.NoncentralThirdLayerFourStructure
public import Erdos1160.NoncentralThirdLayerCommutators

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- If the fixed part of the third layer is the central fourth layer, a mixed
commutator of two elements in the indicated centralizers lies in that fourth layer. -/
theorem mixed_commutator_mem_fourth_of_full_thirdLayer_action
    (hL : Nat.card (exponentTwoLayer (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)))) = 2)
    (hfix : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ⊓ center G ≤
      exponentTwoLayer (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))))
    (r : exponentTwoLayer (⊤ : Subgroup G))
    (hr : ∀ s : exponentTwoLayer (⊤ : Subgroup G), Commute (r : G) (s : G))
    (x : G) (hx : ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute x z) :
    ⁅x, (r : G)⁆ ∈ exponentTwoLayer (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hmem (g : G) : ⁅g, (r : G)⁆ ∈ K := mixed_commutator_mem_exponentTwoLayer r g
  have hcomm (z : G) (hz : z ∈ K) (w : G) (hw : w ∈ K) : Commute z w :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL ⟨z, exponentTwoLayer_le R hz⟩ ⟨w, hw⟩
  apply hfix
  refine ⟨hmem x, mem_center_iff.mpr fun g => ?_⟩
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← nested_commutator_eq_of_centralizes_values hcomm g x (r : G) hmem hx]
  let s : R := ⟨⁅g, x⁆, mem_sup_left (commutator_mem_commutator (mem_top g) (mem_top x))⟩
  exact (hr s).symm.commutator_eq

/-- Lifts that centralize the third layer have squares and mutual
commutators in the center of the second layer. -/
theorem full_thirdLayer_action_upper_relators_centralize_secondLayer
    (hL : Nat.card (exponentTwoLayer (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)))) = 2)
    (x y : G)
    (hx : ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute x z)
    (hy : ∀ z ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute y z)
    (r : exponentTwoLayer (⊤ : Subgroup G)) :
    Commute (r : G) (x ^ 2) ∧ Commute (r : G) ⁅x, y⁆ := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let H := centralizer (K : Set G)
  have hRK (r : R) (z : G) (hz : z ∈ K) : Commute (r : G) z :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r ⟨z, hz⟩
  have hH (h : H) (z : G) (hz : z ∈ K) : Commute (h : G) z :=
    ((mem_centralizer_iff.mp h.property z hz).symm : (h : G) * z = z * h)
  have hxH : x ∈ H := mem_centralizer_iff.mpr fun z hz => (hx z hz).symm.eq
  have hyH : y ∈ H := mem_centralizer_iff.mpr fun z hz => (hy z hz).symm.eq
  exact ⟨lower_commute_square_of_centralizes_nextLayer r x (hRK r) hx,
    lower_commute_commutator_of_centralizes_nextLayer r ⟨x, hxH⟩ ⟨y, hyH⟩ hH
      (fun z hz w hw => hRK ⟨z, exponentTwoLayer_le R hz⟩ w hw)⟩

/-- Quotienting by a fourth layer of order two maps a noncentral third layer
of order eight to a central elementary layer of order four. -/
theorem quotient_by_fourthLayer_of_noncentral_thirdLayer_order_eight [Finite G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    let Q := G ⧸ L
    let A := exponentTwoLayer (⊤ : Subgroup Q)
    let C := exponentTwoLayer A
    Nat.card K = 8 → Nat.card L = 2 → ¬ K ≤ center G →
      ¬ A ≤ center Q ∧ C ≤ center Q ∧ Nat.card C = 4 ∧ ∀ u ∈ C, u ^ 2 = 1 := by
  dsimp only
  intro hK hL hnc
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let Q := G ⧸ L
  let q := QuotientGroup.mk' L
  have hq := QuotientGroup.mk'_surjective L
  have hker : q.ker = L := QuotientGroup.ker_mk' L
  have hmapR : R.map q = exponentTwoLayer (⊤ : Subgroup Q) := by
    rw [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq]
  have hmapK : K.map q = exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup Q)) := by
    rw [exponentTwoLayer_map R q hq, hmapR]
  have hcard : Nat.card (K.map q) = 4 := by
    rw [← relIndex_ker, QuotientGroup.ker_mk']
    have h := relIndex_mul_card (H := L) (K := K)
    rw [inf_eq_left.mpr (exponentTwoLayer_le K), hK, hL] at h
    omega
  have hcent : L ≤ center G := normal_card_two_le_center L hL
  refine ⟨?_, hmapK ▸ exponentTwoLayer_quotient_central K, hmapK ▸ hcard, ?_⟩
  · intro hqcent
    have hsq (z : G) (hz : z ∈ L) : z ^ 2 = 1 :=
      congrArg Subtype.val (hL ▸ (pow_card_eq_one' (x := (⟨z, hz⟩ : L))))
    apply hnc (exponentTwoLayer_le_center_of_commutator_le hcent hsq ?_)
    apply commutator_le.mpr
    intro x hx y _
    rw [← hker]
    change q ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    have hqx : q x ∈ exponentTwoLayer (⊤ : Subgroup Q) := hmapR ▸ mem_map_of_mem q hx
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp (hqcent hqx) (q y)).symm
  · intro u hu
    exact exponentTwoLayer_quotient_square K (hmapK.symm ▸ hu)

end Erdos1160

/-- info: 'Erdos1160.mixed_commutator_mem_fourth_of_full_thirdLayer_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_commutator_mem_fourth_of_full_thirdLayer_action

/-- info: 'Erdos1160.full_thirdLayer_action_upper_relators_centralize_secondLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.full_thirdLayer_action_upper_relators_centralize_secondLayer

/-- info: 'Erdos1160.quotient_by_fourthLayer_of_noncentral_thirdLayer_order_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.quotient_by_fourthLayer_of_noncentral_thirdLayer_order_eight
