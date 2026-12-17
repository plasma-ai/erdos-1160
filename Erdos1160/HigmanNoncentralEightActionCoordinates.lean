module

public import Erdos1160.NoncentralThirdLayerFullActionPairing
public import Erdos1160.NoncentralElementaryThirdLayerFourForm
public import Erdos1160.HigmanCyclicChartAttachmentBasics

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- Choose two scalar conjugation coordinates and identify their common
kernel with the centralizer of the third layer. -/
theorem exists_noncentralEight_action_coordinates {G : Type*} [Group G] [Finite G] :
    let K := ThirdLayer G
    let L := exponentTwoLayer K
    let T := ExponentTwoLayerSpace K
    Nat.card K = 8 → Nat.card L = 2 → K ⊓ center G ≤ L →
    ∃ (e : L ≃* Multiplicative (ZMod 2)) (b : Module.Basis (Fin 2) (ZMod 2) T)
      (a : FirstSpace G →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      Function.Surjective a ∧
      (∀ (z : K) (g : G) (i : Fin 2),
        (Additive.ofMul (QuotientGroup.mk' (L.subgroupOf K) z) : T) = b i →
        ((e.symm (Multiplicative.ofAdd (a (firstClass g) i))) : G) = ⁅(z : G), g⁆) ∧
      ∀ g : G, firstClass g ∈ a.ker ↔ ∀ z ∈ K, Commute g z := by
  dsimp only
  intro hK hL hfix
  let K := ThirdLayer G
  let T := ExponentTwoLayerSpace K
  obtain ⟨hdim, e, A, hs, hA, hker⟩ := exists_noncentral_thirdLayer_order_eight_full_action hK hL hfix
  let _ : Finite T := finite_exponentTwoLayerSpace K
  let _ : Module.Finite (ZMod 2) T := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 2) T hdim
  let a : FirstSpace G →ₗ[ZMod 2] (Fin 2 → ZMod 2) := LinearMap.pi fun i => A (b i)
  have ha : Function.Surjective a := by
    intro f
    obtain ⟨u, hu⟩ := hs (b.constr (ZMod 2) f)
    refine ⟨u, funext fun i => ?_⟩
    change A.flip u (b i) = f i
    rw [hu, Module.Basis.constr_basis]
  refine ⟨e, b, a, ha, ?_, fun g => ?_⟩
  · intro z g i hz
    have he := hA z g
    change ((e.symm (Multiplicative.ofAdd (A (Additive.ofMul (QuotientGroup.mk' ((exponentTwoLayer K).subgroupOf K) z) : T)
      (firstClass g)))) : G) = _ at he
    rw [hz] at he
    exact he
  · have he : firstClass g ∈ a.ker ↔ firstClass g ∈ A.flip.ker := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      constructor
      · intro h
        apply b.ext
        intro i
        exact congrFun h i
      · intro h
        funext i
        exact congrArg (fun u : T →ₗ[ZMod 2] ZMod 2 => u (b i)) h
    have hs := hker g
    change firstClass g ∈ A.flip.ker ↔ ∀ z : K, Commute (z : G) g at hs
    rw [he, hs]
    exact ⟨fun h z hz => (h ⟨z, hz⟩).symm, fun h z => (h z z.property).symm⟩

/-- The lower commutators give an alternating form whenever the fourth
layer is a central involution. -/
theorem exists_orderEight_lower_alternating_form {G : Type*} [Group G]
    (hL : Nat.card (exponentTwoLayer (ThirdLayer G)) = 2)
    (e : exponentTwoLayer (ThirdLayer G) ≃* Multiplicative (ZMod 2)) :
    let R := SecondLayer G
    let K := ThirdLayer G
    let L := exponentTwoLayer K
    let eR := (Subgroup.subgroupOfEquivOfLe
      (show L ≤ R from (exponentTwoLayer_le K).trans (exponentTwoLayer_le R))).trans e
    ∃ (B : LinearMap.BilinForm (ZMod 2) (SecondSpace G))
      (hmem : ∀ r s : R, ⁅r, s⁆ ∈ L.subgroupOf R),
      B.IsAlt ∧
      (∀ r s : R, B (secondClass r) (secondClass s) = (eR ⟨⁅r, s⁆, hmem r s⟩).toAdd) ∧
      (B = 0 ↔ IsMulCommutative R) := by
  dsimp only
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := exponentTwoLayer K
  let eR : L.subgroupOf R ≃* Multiplicative (ZMod 2) :=
    (Subgroup.subgroupOfEquivOfLe ((exponentTwoLayer_le K).trans (exponentTwoLayer_le R))).trans e
  let q : R →* Multiplicative (SecondSpace G) := QuotientGroup.mk' (K.subgroupOf R)
  have hqker : q.ker ≤ center R := by
    rw [show q.ker = K.subgroupOf R from QuotientGroup.ker_mk' _]
    intro x hx
    exact mem_center_iff.mpr fun y => Subtype.ext
      (secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL y ⟨x, hx⟩).eq
  have hc : L.subgroupOf R ≤ center R := by
    intro x hx
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp (normal_card_two_le_center L hL hx) (y : G))
  have hm (r s : R) : ⁅r, s⁆ ∈ L.subgroupOf R :=
    secondLayer_commutator_le_fourthLayer (commutator_mem_commutator r.property s.property)
  obtain ⟨B, hB, hb⟩ := exists_scalarAlternatingForm_of_central_quotient q
    (QuotientGroup.mk'_surjective _) hqker (L.subgroupOf R) hc hm eR.toMonoidHom
  refine ⟨B, hm, hB, hb, ?_⟩
  constructor
  · intro hz
    refine isMulCommutative_iff.mpr fun r s => commutatorElement_eq_one_iff_mul_comm.mp ?_
    have h := hb r s
    rw [hz, LinearMap.zero_apply] at h
    have h1 : eR ⟨⁅r, s⁆, hm r s⟩ = 1 := Multiplicative.toAdd.injective h.symm
    exact congrArg Subtype.val (eR.injective (h1.trans eR.map_one.symm))
  · intro h
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    obtain ⟨r, hr⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) u.toMul
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) v.toMul
    have hru : secondClass r = u := congrArg Additive.ofMul hr
    have hsv : secondClass s = v := congrArg Additive.ofMul hs
    change B u v = 0
    rw [← hru, ← hsv]
    change B (q r).toAdd (q s).toAdd = 0
    rw [hb]
    have hcomm : Commute r s := isMulCommutative_iff.mp h r s
    have h1 : (⟨⁅r, s⁆, hm r s⟩ : L.subgroupOf R) = 1 := Subtype.ext hcomm.commutator_eq
    rw [h1, map_one, toAdd_one]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralEight_action_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralEight_action_coordinates

/-- info: 'Erdos1160.Higman.exists_orderEight_lower_alternating_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_orderEight_lower_alternating_form
