module

public import Erdos1160.CentralQuotientCommutator
public import Erdos1160.HigmanCyclicChartAttachmentBasics

/-!
# The binary leading commutator pairing
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

local notation "𝔽₂" => ZMod 2

/-- The ordinary derived subgroup modulo its squares and ambient commutators. -/
abbrev OrdinaryLeadingSpace (G : Type*) [Group G] :=
  ExponentTwoLayerSpace (commutator G)

private theorem commutator_in_derived {G : Type*} [Group G] (x y : G) :
    ⁅x, y⁆ ∈ commutator G :=
  commutator_mem_commutator (mem_top x) (mem_top y)

/-- The image of an actual group commutator in the binary second layer. -/
def ordinaryCommutatorClass {G : Type*} [Group G] (x y : G) : OrdinaryLeadingSpace G :=
  Additive.ofMul (QuotientGroup.mk' ((exponentTwoLayer (commutator G)).subgroupOf (commutator G))
    ⟨⁅x, y⁆, commutator_mem_commutator (mem_top x) (mem_top y)⟩)

/-- The group commutator induces a binary alternating pairing from the first
quotient to the ordinary second layer. -/
theorem exists_ordinaryLeadingCommutatorPairing (G : Type*) [Group G] :
    ∃ β : FirstSpace G →ₗ[𝔽₂] FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G,
      (∀ x, β x x = 0) ∧
      ∀ x y : G, β (firstClass x) (firstClass y) = ordinaryCommutatorClass x y := by
  let D := commutator G
  let N := exponentTwoLayer D
  let Q := G ⧸ N
  let q : G →* Q := QuotientGroup.mk' N
  let C := D.map q
  let W := ExponentTwoLayerQuotient D
  let qW : D →* W := QuotientGroup.mk' (N.subgroupOf D)
  have hcent : C ≤ center Q := exponentTwoLayer_quotient_central D
  have hc : ⁅(⊤ : Subgroup Q), ⊤⁆ ≤ C :=
    (map_commutator_of_surjective (QuotientGroup.mk'_surjective N)).ge
  let : C.Normal := normal_of_le_center hcent
  let r : D →* C :=
    (q.comp D.subtype).codRestrict C (fun x => mem_map_of_mem q x.property)
  have hr : Function.Surjective r := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hker : N.subgroupOf D = r.ker := by
    ext x
    constructor
    · intro hx
      exact Subtype.ext ((QuotientGroup.eq_one_iff (N := N) (x : G)).mpr hx)
    · intro hx
      exact (QuotientGroup.eq_one_iff (N := N) (x : G)).mp (congrArg Subtype.val hx)
  let e : W ≃* C := QuotientGroup.liftEquiv _ hr hker
  let m := centralQuotientCommutator hcent hc e.symm.toMonoidHom
  let π : G →* Q ⧸ C := (QuotientGroup.mk' C).comp q
  let f : G →* (G →* W) := (MonoidHom.compHom' π).comp (m.comp π)
  have hf (x y : G) : f x y = qW ⟨⁅x, y⁆, commutator_in_derived x y⟩ := by
    change m (QuotientGroup.mk' C (q x)) (QuotientGroup.mk' C (q y)) = _
    rw [centralQuotientCommutator_mk]
    have hxy : (⟨⁅q x, q y⁆, hc (commutator_in_derived (q x) (q y))⟩ : C) =
        r ⟨⁅x, y⁆, commutator_in_derived x y⟩ :=
      Subtype.ext (map_commutatorElement q x y).symm
    rw [hxy]
    change e.symm (e (qW ⟨⁅x, y⁆, commutator_in_derived x y⟩)) = _
    exact e.symm_apply_apply _
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let V := ExponentTwoLayerQuotient (⊤ : Subgroup G)
  have hR : R ≤ f.ker :=
    exponentTwoLayer_top_le_ker f (fun _ _ => Commute.all _ _) (fun x => by
      apply MonoidHom.ext
      intro y
      change (f x y) ^ 2 = 1
      exact exponentTwoLayerQuotient_sq D _)
  let left : V →* (G →* W) := QuotientGroup.lift (R.subgroupOf ⊤)
    (f.comp (⊤ : Subgroup G).subtype) (fun _ hx => hR hx)
  let right (x : V) : V →* W :=
    QuotientGroup.lift (R.subgroupOf ⊤) ((left x).comp (⊤ : Subgroup G).subtype) (fun y hy =>
      exponentTwoLayer_top_le_ker (left x) (fun _ _ => Commute.all _ _)
        (fun z => exponentTwoLayerQuotient_sq D (left x z)) hy)
  let paired : V →* (V →* W) :=
    { toFun := right
      map_one' := by
        apply MonoidHom.ext
        intro y
        obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf ⊤) y
        change left 1 z = 1
        exact DFunLike.congr_fun (map_one left) (z : G)
      map_mul' := by
        intro x y
        apply MonoidHom.ext
        intro t
        obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf ⊤) t
        change left (x * y) z = left x z * left y z
        exact DFunLike.congr_fun (map_mul left x y) (z : G) }
  let a : FirstSpace G →+ (FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G) :=
    { toFun := fun x => (show FirstSpace G →+ OrdinaryLeadingSpace G from
          (paired x.toMul).toAdditive).toZModLinearMap 2
      map_zero' := by
        apply LinearMap.ext
        intro y
        change Additive.ofMul (paired 1 y.toMul) = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        change Additive.ofMul (paired (x.toMul * y.toMul) z.toMul) =
          Additive.ofMul (paired x.toMul z.toMul) + Additive.ofMul (paired y.toMul z.toMul)
        rw [map_mul]
        rfl }
  let β := a.toZModLinearMap 2
  have hβ (x y : G) : β (firstClass x) (firstClass y) = ordinaryCommutatorClass x y :=
    congrArg Additive.ofMul (hf x y)
  refine ⟨β, ?_, hβ⟩
  intro u
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (R.subgroupOf ⊤) u.toMul
  have hu : firstClass (x : G) = u := congrArg Additive.ofMul hx
  rw [← hu, hβ]
  change Additive.ofMul (qW ⟨⁅(x : G), (x : G)⁆, _⟩) = 0
  rw [show (⟨⁅(x : G), (x : G)⁆, commutator_in_derived (x : G) (x : G)⟩ : D) = 1 from
    Subtype.ext (commutatorElement_self (x : G)), map_one]
  rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_ordinaryLeadingCommutatorPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_ordinaryLeadingCommutatorPairing
