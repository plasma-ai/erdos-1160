module

public import Erdos1160.NoncentralElementaryThirdLayer
public import Erdos1160.NoncentralThirdLayerFourAction
public import Erdos1160.HigmanRankOneAlternating
public import Erdos1160.ExponentTwoLayerChildren

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Every element that acts nontrivially on an order-four normal subgroup
fixes exactly its central order-two layer. -/
theorem mem_exponentTwoLayer_of_commute_of_noncentralCardFour [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4)
    (hL : Nat.card (exponentTwoLayer K) = 2) (hnc : ¬ K ≤ center G)
    (g : G) (hg : ¬ ∀ z ∈ K, Commute g z) (z : G) (hz : z ∈ K) (hgz : Commute g z) :
    z ∈ exponentTwoLayer K := by
  obtain ⟨u, l, _, _, _, _, _, _, _, hcoord⟩ := exists_noncentralCardFour_action K hK hL hnc
  let L := exponentTwoLayer K
  have hcL := normal_card_two_le_center L hL
  have hl : Commute g (l : G) := mem_center_iff.mp (hcL l.property) g
  obtain ⟨b, c, he⟩ := hcoord ⟨z, hz⟩
  change z = (l : G) ^ b.val * (u : G) ^ c.val at he
  have hc : c.val = 0 ∨ c.val = 1 := by have := c.val_lt; omega
  rcases hc with hc | hc
  · rw [he, hc, pow_zero, mul_one]
    exact L.pow_mem l.property _
  · exfalso
    have hgz' : Commute g ((l : G) ^ b.val * (u : G)) := by simpa only [he, hc, pow_one] using hgz
    have hu : Commute g (u : G) := by
      simpa only [inv_mul_cancel_left] using ((hl.pow_right b.val).inv_right.mul_right hgz')
    apply hg
    intro w hw
    obtain ⟨b', c', he'⟩ := hcoord ⟨w, hw⟩
    change w = (l : G) ^ b'.val * (u : G) ^ c'.val at he'
    rw [he']
    exact (hl.pow_right b'.val).mul_right (hu.pow_right c'.val)

/-- A finite 2-group with a noncentral elementary third layer of order four
has a nonzero alternating form on its second-layer quotient, read from the
commutators of second-layer lifts. -/
theorem exists_nonzero_secondLayer_alternatingForm_of_noncentral_elementary_four [Finite G]
    (hG : IsPGroup 2 G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    let W := ExponentTwoLayerSpace R
    let q : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
    Nat.card K = 4 → ¬ K ≤ center G → (∀ z ∈ K, z ^ 2 = 1) →
    ∃ (e : L.subgroupOf R ≃* Multiplicative (ZMod 2)) (B : LinearMap.BilinForm (ZMod 2) W)
      (hmem : ∀ r s : R, ⁅r, s⁆ ∈ L.subgroupOf R),
      B.IsAlt ∧ B ≠ 0 ∧ ∀ r s : R, B (q r).toAdd (q s).toAdd = (e ⟨⁅r, s⁆, hmem r s⟩).toAdd := by
  dsimp only
  intro hK hnc h₂
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  let A := L.subgroupOf R
  let W := ExponentTwoLayerSpace R
  let q : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
  have hL := exponentTwoLayer_card_two_of_noncentral_card_four hG K hK hnc
  have hcL := normal_card_two_le_center L hL
  have hCK (r : R) (z : G) (hz : z ∈ K) : Commute (r : G) z :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r ⟨z, hz⟩
  obtain ⟨x, hx⟩ : ∃ x : G, ¬ ∀ z ∈ K, Commute x z := by
    by_contra! h
    exact hnc fun z hz => mem_center_iff.mpr fun x => (h x z hz).eq
  have hn := not_isMulCommutative_secondLayer_of_noncentral_elementary_thirdLayer hcL hCK h₂ x hx
    (mem_exponentTwoLayer_of_commute_of_noncentralCardFour K hK hL hnc)
  have hAr : L ≤ R := (exponentTwoLayer_le K).trans (exponentTwoLayer_le R)
  have hAc : Nat.card A = 2 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAr).toEquiv).trans hL
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : A ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq hAc (Nat.card_zmod 2)
  have hqker : q.ker ≤ center R := by
    change (QuotientGroup.mk' (K.subgroupOf R)).ker ≤ center R
    rw [QuotientGroup.ker_mk']
    intro r hr
    exact mem_center_iff.mpr fun s => Subtype.ext (hCK s r hr).eq
  have hAcen : A ≤ center R := by
    intro r hr
    exact mem_center_iff.mpr fun s => Subtype.ext ((mem_center_iff.mp (hcL hr) (s : G)))
  have hmem (r s : R) : ⁅r, s⁆ ∈ A :=
    secondLayer_commutator_le_fourthLayer (commutator_mem_commutator r.property s.property)
  obtain ⟨B, hb, hB⟩ := Higman.exists_scalarAlternatingForm_of_central_quotient q
    (QuotientGroup.mk'_surjective _) hqker A hAcen hmem e.toMonoidHom
  refine ⟨e, B, hmem, hb, ?_, hB⟩
  intro he
  apply hn
  refine isMulCommutative_iff.mpr fun r s => commutatorElement_eq_one_iff_mul_comm.mp ?_
  have hz := hB r s
  rw [he] at hz
  have hon : e (⟨⁅r, s⁆, hmem r s⟩ : A) = 1 := by exact hz.symm
  exact congrArg Subtype.val (e.injective (hon.trans e.map_one.symm))

/-- The radical of the lower commutator form consists exactly of the lower
coordinates whose lifts centralize the second layer. -/
theorem secondLayer_quotient_mem_ker_form_iff_commute :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    let W := ExponentTwoLayerSpace R
    let q : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
    ∀ (e : L.subgroupOf R ≃* Multiplicative (ZMod 2)) (B : LinearMap.BilinForm (ZMod 2) W)
      (hmem : ∀ r s : R, ⁅r, s⁆ ∈ L.subgroupOf R),
      (∀ r s : R, B (q r).toAdd (q s).toAdd = (e ⟨⁅r, s⁆, hmem r s⟩).toAdd) →
      ∀ r : R, (q r).toAdd ∈ LinearMap.ker B ↔ ∀ s : R, Commute (r : G) (s : G) := by
  dsimp only
  intro e B hmem hB r
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let W := ExponentTwoLayerSpace R
  let q : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
  constructor
  · intro hr s
    have hz : B (q r).toAdd (q s).toAdd = 0 := congrArg (fun f : W →ₗ[ZMod 2] ZMod 2 => f (q s).toAdd) hr
    rw [hB] at hz
    have ho : e ⟨⁅r, s⁆, hmem r s⟩ = 1 := hz
    have he : (⟨⁅r, s⁆, hmem r s⟩ : (exponentTwoLayer K).subgroupOf R) = 1 :=
      e.injective (ho.trans e.map_one.symm)
    apply commutatorElement_eq_one_iff_commute.mp
    exact congrArg (fun a : (exponentTwoLayer K).subgroupOf R => ((a : R) : G)) he
  · intro hr
    change B (q r).toAdd = 0
    apply LinearMap.ext
    intro w
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) (Multiplicative.ofAdd w)
    have hw : (q s).toAdd = w := congrArg Multiplicative.toAdd hs
    rw [← hw, hB, show (⟨⁅r, s⁆, hmem r s⟩ : (exponentTwoLayer K).subgroupOf R) = 1 from
      Subtype.ext (Subtype.ext (hr s).commutator_eq), map_one]
    rfl

end Erdos1160

/-- info: 'Erdos1160.mem_exponentTwoLayer_of_commute_of_noncentralCardFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mem_exponentTwoLayer_of_commute_of_noncentralCardFour

/-- info: 'Erdos1160.exists_nonzero_secondLayer_alternatingForm_of_noncentral_elementary_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nonzero_secondLayer_alternatingForm_of_noncentral_elementary_four

/-- info: 'Erdos1160.secondLayer_quotient_mem_ker_form_iff_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.secondLayer_quotient_mem_ker_form_iff_commute
