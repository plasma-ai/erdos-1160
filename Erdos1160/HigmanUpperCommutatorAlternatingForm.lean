module

public import Erdos1160.HigmanCyclicChartAttachmentBasics
public import Erdos1160.HigmanRankOneAlternating

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

local notation "𝔽₂" => ZMod 2

/-- Each scalar coordinate of the upper commutator is an alternating form
on the first exponent-two quotient. -/
theorem exists_upperCommutatorAlternatingForm {G : Type*} [Group G]
    (τ : SecondSpace G →ₗ[𝔽₂] 𝔽₂) :
    ∃ B : LinearMap.BilinForm 𝔽₂ (FirstSpace G), B.IsAlt ∧
      ∀ x y : G, B (firstClass x) (firstClass y) = τ (secondClass (secondCommutator x y)) := by
  let R := SecondLayer G
  let K := ThirdLayer G
  let V := FirstSpace G
  let W := SecondSpace G
  let Q := G ⧸ K
  let q : G →* Q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  let A := R.map q
  have hAeq : A = exponentTwoLayer (⊤ : Subgroup Q) := by
    change (exponentTwoLayer (⊤ : Subgroup G)).map q = exponentTwoLayer (⊤ : Subgroup Q)
    rw [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq]
  have hA : A ≤ center Q := exponentTwoLayer_quotient_central R
  have hc (x y : Q) : ⁅x, y⁆ ∈ A := hAeq.symm ▸ ambient_commutator_mem_second x y
  let p : G →* Multiplicative V := (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))).comp
    (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have hp : Function.Surjective p := (QuotientGroup.mk'_surjective _).comp Subgroup.topEquiv.symm.surjective
  have hpker : p.ker = R := by
    ext x
    change QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩ = 1 ↔ x ∈ R
    exact QuotientGroup.eq_one_iff _
  let π : Q →* Multiplicative V := QuotientGroup.lift K p (hpker.symm ▸ exponentTwoLayer_le R)
  have hπq (x : G) : π (q x) = p x := rfl
  have hπ : Function.Surjective π := by
    intro v
    obtain ⟨x, hx⟩ := hp v
    exact ⟨q x, (hπq x).trans hx⟩
  have hπker : π.ker ≤ center Q := by
    intro y hy
    obtain ⟨x, rfl⟩ := hq y
    have hx : x ∈ p.ker := (hπq x).symm.trans hy
    rw [hpker] at hx
    exact hA (mem_map_of_mem q hx)
  let r : R →* A := (q.comp R.subtype).codRestrict A (fun x => mem_map_of_mem q x.property)
  have hr : Function.Surjective r := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hker : K.subgroupOf R = r.ker := by
    ext x
    constructor
    · intro hx
      exact Subtype.ext ((QuotientGroup.eq_one_iff (N := K) (x : G)).mpr hx)
    · intro hx
      exact (QuotientGroup.eq_one_iff (N := K) (x : G)).mp (congrArg Subtype.val hx)
  let e : Multiplicative W ≃* A := QuotientGroup.liftEquiv _ hr hker
  let scalar : A →* Multiplicative 𝔽₂ := τ.toAddMonoidHom.toMultiplicative.comp e.symm.toMonoidHom
  obtain ⟨B, hAlt, hB⟩ := exists_scalarAlternatingForm_of_central_quotient π hπ hπker A hA hc scalar
  refine ⟨B, hAlt, fun x y => ?_⟩
  have h := hB (q x) (q y)
  rw [hπq, hπq] at h
  have ht : (⟨⁅q x, q y⁆, hc (q x) (q y)⟩ : A) = r (secondCommutator x y) := by
    apply Subtype.ext
    exact (map_commutatorElement q x y).symm
  rw [ht] at h
  have hE : e (Multiplicative.ofAdd (secondClass (secondCommutator x y))) = r (secondCommutator x y) := rfl
  rw [← hE] at h
  change B (firstClass x) (firstClass y) = τ (e.symm (e (Multiplicative.ofAdd
    (secondClass (secondCommutator x y))))).toAdd at h
  rwa [e.symm_apply_apply, toAdd_ofAdd] at h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_upperCommutatorAlternatingForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_upperCommutatorAlternatingForm
