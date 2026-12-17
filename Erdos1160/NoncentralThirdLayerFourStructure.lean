module

public import Erdos1160.ExponentTwoLayerChainCoverage
public import Erdos1160.ThirdLayerCommutatorPairing
public import Erdos1160.ThirdLayerCentralStructure

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- A noncentral normal subgroup of order four in a finite 2-group has an
exponent-two child of order two. -/
theorem exponentTwoLayer_card_two_of_noncentral_card_four [Finite G] (hG : IsPGroup 2 G)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4) (hnc : ¬ K ≤ center G) :
    Nat.card (exponentTwoLayer K) = 2 := by
  have hquot : IsPGroup 2 (G ⧸ (⊥ : Subgroup G)) := hG.of_equiv QuotientGroup.quotientBot.symm
  have hind : 2 ∣ (⊥ : Subgroup G).relIndex K := by rw [relIndex_bot_left, hK]; decide
  obtain ⟨C, hCn, _, hCK, hrel, _⟩ :=
    exists_exponentTwoLayerCardTwoAbove (bot_le : (⊥ : Subgroup G) ≤ K) hquot hind
  let _ := hCn
  have hC : Nat.card C = 2 := by rwa [relIndex_bot_left] at hrel
  let q := QuotientGroup.mk' C
  have hker : q.ker = C := QuotientGroup.ker_mk' C
  have hmul := relIndex_mul_card (H := C) (K := K)
  rw [inf_eq_left.mpr hCK, hC, hK] at hmul
  have hqK : Nat.card (K.map q) = 2 := by
    rw [← relIndex_ker, hker]
    omega
  let _ : (K.map q).Normal := (inferInstance : K.Normal).map q (QuotientGroup.mk'_surjective C)
  have hcenter := normal_card_two_le_center (K.map q) hqK
  have hLC : exponentTwoLayer K ≤ C := by
    apply sup_le
    · apply commutator_le.mpr
      intro x hx y _
      rw [← hker]
      change q ⁅x, y⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_center_iff.mp (hcenter (mem_map_of_mem q hx)) (q y)).symm
    · apply normalClosure_le_normal
      rintro _ ⟨x, hx, rfl⟩
      rw [← hker]
      change q (x ^ 2) = 1
      rw [map_pow]
      exact congrArg Subtype.val (hqK ▸ (pow_card_eq_one' (x := (⟨q x, mem_map_of_mem q hx⟩ : K.map q))))
  have hnot : exponentTwoLayer K ≠ ⊥ := by
    intro he
    apply hnc
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have h : ⁅x, y⁆ ∈ exponentTwoLayer K := mem_sup_left (commutator_mem_commutator hx (mem_top y))
    rw [he, mem_bot] at h
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  have hdvd := card_dvd_of_le hLC
  rw [hC] at hdvd
  have hlt := (one_lt_card_iff_ne_bot (H := exponentTwoLayer K)).mpr hnot
  exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hlt

/-- The image of a subgroup of order four in its exponent-two quotient has
order two if its exponent-two child has order two. -/
theorem card_map_exponentTwoLayer_quotient_of_card_four [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4) (hL : Nat.card (exponentTwoLayer K) = 2) :
    Nat.card (K.map (QuotientGroup.mk' (exponentTwoLayer K))) = 2 := by
  rw [← relIndex_ker, QuotientGroup.ker_mk']
  have h := relIndex_mul_card (H := exponentTwoLayer K) (K := K)
  rw [inf_eq_left.mpr (exponentTwoLayer_le K), hL, hK] at h
  omega

/-- The second layer centralizes a normal third layer of order four when the
fourth layer has order two. -/
theorem secondLayer_commute_thirdLayer_of_fourthLayer_card_two
    (hL : Nat.card (exponentTwoLayer (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)))) = 2)
    (r : exponentTwoLayer (⊤ : Subgroup G))
    (k : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) : Commute (r : G) (k : G) := by
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  let L := exponentTwoLayer K
  have hcent := normal_card_two_le_center L hL
  have hKL : ⁅K, ⊤⁆ ≤ L := le_sup_left
  let f := centralCommutatorRight hcent hKL k
  have hf (x : G) : f x ∈ L := hKL (commutator_mem_commutator k.property (mem_top x))
  have hker := exponentTwoLayer_top_le_ker f
    (fun x y => (mem_center_iff.mp (hcent (hf y)) (f x))) (fun x => by
      exact congrArg Subtype.val (hL ▸ (pow_card_eq_one' (x := (⟨f x, hf x⟩ : L)))))
  exact (commutatorElement_eq_one_iff_commute.mp (hker r.property)).symm

/-- In the quotient by the fourth layer, the third layer is the central image
of the original third layer. The second layer of the original group is
therefore abelian modulo the fourth layer. -/
theorem secondLayer_commutator_le_fourthLayer :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    ⁅R, R⁆ ≤ exponentTwoLayer (exponentTwoLayer R) := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let q := QuotientGroup.mk' L
  have hq := QuotientGroup.mk'_surjective L
  have hker : q.ker = L := QuotientGroup.ker_mk' L
  have hR : R.map q = exponentTwoLayer (⊤ : Subgroup (G ⧸ L)) := by
    rw [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq]
  have hK : K.map q = exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup (G ⧸ L))) := by
    rw [exponentTwoLayer_map R q hq, hR]
  have hcent := exponentTwoLayer_quotient_central K
  change K.map q ≤ center (G ⧸ L) at hcent
  rw [hK] at hcent
  have hcomm := isMulCommutative_iff.mp (isMulCommutative_secondLayer_of_central_thirdLayer hcent)
  apply commutator_le.mpr
  intro x hx y hy
  change ⁅x, y⁆ ∈ L
  rw [← hker]
  change q ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  have hx' : q x ∈ exponentTwoLayer (⊤ : Subgroup (G ⧸ L)) := hR ▸ mem_map_of_mem q hx
  have hy' : q y ∈ exponentTwoLayer (⊤ : Subgroup (G ⧸ L)) := hR ▸ mem_map_of_mem q hy
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg Subtype.val (hcomm (⟨q x, hx'⟩ : exponentTwoLayer ⊤) ⟨q y, hy'⟩))

/-- An exponent-two layer is central when the incoming commutator subgroup is
central of exponent dividing two. -/
theorem exponentTwoLayer_le_center_of_commutator_le {R L : Subgroup G}
    (hcent : L ≤ center G) (hsq : ∀ z ∈ L, z ^ 2 = 1) (hcomm : ⁅R, ⊤⁆ ≤ L) :
    exponentTwoLayer R ≤ center G := by
  apply sup_le (hcomm.trans hcent)
  apply normalClosure_le_normal
  rintro _ ⟨x, hx, rfl⟩
  apply mem_center_iff.mpr
  intro y
  let f := centralCommutatorLeft hcent hcomm y
  have hxy : f ⟨x, hx⟩ ∈ L := hcomm (commutator_mem_commutator hx (mem_top y))
  have he : ⁅x ^ 2, y⁆ = 1 := (f.map_pow (⟨x, hx⟩ : R) 2).trans (hsq _ hxy)
  exact (commutatorElement_eq_one_iff_mul_comm.mp he).symm

/-- A noncentral third layer of order four becomes a central third layer of
order two after quotienting by the fourth layer. The second layer remains
noncentral in the quotient. -/
theorem noncentralThirdLayerOrderFour_quotient_structure [Finite G] (hG : IsPGroup 2 G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    Nat.card K = 4 → ¬ K ≤ center G →
      Nat.card L = 2 ∧ L ≤ center G ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup (G ⧸ L)))) = 2 ∧
      ¬ exponentTwoLayer (⊤ : Subgroup (G ⧸ L)) ≤ center (G ⧸ L) := by
  dsimp only
  intro hK hnc
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let q := QuotientGroup.mk' L
  have hq := QuotientGroup.mk'_surjective L
  have hker : q.ker = L := QuotientGroup.ker_mk' L
  have hmapR : R.map q = exponentTwoLayer (⊤ : Subgroup (G ⧸ L)) := by
    rw [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq]
  have hmapK : K.map q = exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup (G ⧸ L))) := by
    rw [exponentTwoLayer_map R q hq, hmapR]
  have hL := exponentTwoLayer_card_two_of_noncentral_card_four hG K hK hnc
  have hcent := normal_card_two_le_center L hL
  refine ⟨hL, hcent, hmapK ▸ card_map_exponentTwoLayer_quotient_of_card_four K hK hL, ?_⟩
  intro hqcent
  have hsq (z : G) (hz : z ∈ L) : z ^ 2 = 1 :=
    congrArg Subtype.val (hL ▸ (pow_card_eq_one' (x := (⟨z, hz⟩ : L))))
  apply hnc (exponentTwoLayer_le_center_of_commutator_le hcent hsq ?_)
  apply commutator_le.mpr
  intro x hx y _
  rw [← hker]
  change q ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  have hqx : q x ∈ exponentTwoLayer (⊤ : Subgroup (G ⧸ L)) := hmapR ▸ mem_map_of_mem q hx
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp (hqcent hqx) (q y)).symm

end Erdos1160

/-- info: 'Erdos1160.exponentTwoLayer_card_two_of_noncentral_card_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponentTwoLayer_card_two_of_noncentral_card_four

/-- info: 'Erdos1160.secondLayer_commute_thirdLayer_of_fourthLayer_card_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.secondLayer_commute_thirdLayer_of_fourthLayer_card_two

/-- info: 'Erdos1160.secondLayer_commutator_le_fourthLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.secondLayer_commutator_le_fourthLayer

/-- info: 'Erdos1160.noncentralThirdLayerOrderFour_quotient_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.noncentralThirdLayerOrderFour_quotient_structure
