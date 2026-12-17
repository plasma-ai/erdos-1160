module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Submodule.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

variable {G R V : Type*} [Group G] [Ring R] [AddCommGroup V] [Module R V]

/-- Restrict a group homomorphism to the preimage of a submodule and to that
submodule in the codomain. -/
def submodulePreimageHom (f : G →* Multiplicative V) (W : Submodule R V) :
    W.toAddSubgroup.toSubgroup.comap f →* Multiplicative W where
  toFun x := Multiplicative.ofAdd ⟨(f x).toAdd, x.property⟩
  map_one' := Subtype.ext (congrArg Multiplicative.toAdd f.map_one)
  map_mul' x y := Subtype.ext (congrArg Multiplicative.toAdd (f.map_mul x y))

@[simp]
theorem coe_submodulePreimageHom_apply (f : G →* Multiplicative V) (W : Submodule R V)
    (x : W.toAddSubgroup.toSubgroup.comap f) :
    ((submodulePreimageHom f W x).toAdd : V) = (f x).toAdd := rfl

/-- A surjective homomorphism remains surjective onto the chosen submodule. -/
theorem submodulePreimageHom_surjective (f : G →* Multiplicative V) (hf : Function.Surjective f)
    (W : Submodule R V) : Function.Surjective (submodulePreimageHom f W) := by
  intro w
  obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd (w.toAdd : V))
  have hw : g ∈ W.toAddSubgroup.toSubgroup.comap f := by
    change (f g).toAdd ∈ W
    rw [hg]
    exact w.toAdd.property
  exact ⟨⟨g, hw⟩, Subtype.ext (congrArg Multiplicative.toAdd hg)⟩

/-- The restricted kernel consists of the original kernel elements in its domain. -/
theorem submodulePreimageHom_ker (f : G →* Multiplicative V) (W : Submodule R V) :
    (submodulePreimageHom f W).ker = f.ker.subgroupOf (W.toAddSubgroup.toSubgroup.comap f) := by
  ext g
  change submodulePreimageHom f W g = 1 ↔ f g = 1
  constructor
  · intro hg
    exact congrArg Subtype.val hg
  · intro hg
    exact Subtype.ext hg

/-- If the original map starts on a subgroup, the same restriction can be
viewed as a map from the corresponding subgroup of the ambient group. -/
noncomputable def submodulePreimageMapHom (P : Subgroup G) (f : P →* Multiplicative V)
    (W : Submodule R V) : (W.toAddSubgroup.toSubgroup.comap f).map P.subtype →* Multiplicative W :=
  (submodulePreimageHom f W).comp
    ((W.toAddSubgroup.toSubgroup.comap f).equivMapOfInjective P.subtype P.subtype_injective).symm.toMonoidHom

@[simp]
theorem coe_submodulePreimageMapHom_apply (P : Subgroup G) (f : P →* Multiplicative V)
    (W : Submodule R V) (x : (W.toAddSubgroup.toSubgroup.comap f).map P.subtype) :
    ((submodulePreimageMapHom P f W x).toAdd : V) =
      (f ⟨x, Subgroup.map_subtype_le _ x.property⟩).toAdd := by
  let S := W.toAddSubgroup.toSubgroup.comap f
  let e := S.equivMapOfInjective P.subtype P.subtype_injective
  have he : ((e.symm x : S) : P) = ⟨x, Subgroup.map_subtype_le _ x.property⟩ := by
    apply Subtype.ext
    change P.subtype (e.symm x).val = (x : G)
    calc
      _ = (e (e.symm x) : G) :=
        (Subgroup.coe_equivMapOfInjective_apply S P.subtype P.subtype_injective (e.symm x)).symm
      _ = (x : G) := congrArg Subtype.val (e.apply_symm_apply x)
  change ((submodulePreimageHom f W (e.symm x)).toAdd : V) = _
  rw [coe_submodulePreimageHom_apply, he]

/-- Transporting the restriction into the ambient group preserves surjectivity. -/
theorem submodulePreimageMapHom_surjective (P : Subgroup G) (f : P →* Multiplicative V)
    (hf : Function.Surjective f) (W : Submodule R V) :
    Function.Surjective (submodulePreimageMapHom P f W) :=
  (submodulePreimageHom_surjective f hf W).comp
    ((W.toAddSubgroup.toSubgroup.comap f).equivMapOfInjective P.subtype P.subtype_injective).symm.surjective

/-- The transported kernel is the image of the original kernel, viewed in the
restricted ambient subgroup. -/
theorem submodulePreimageMapHom_ker (P : Subgroup G) (f : P →* Multiplicative V)
    (W : Submodule R V) :
    (submodulePreimageMapHom P f W).ker =
      (f.ker.map P.subtype).subgroupOf ((W.toAddSubgroup.toSubgroup.comap f).map P.subtype) := by
  ext x
  let y : P := ⟨x, Subgroup.map_subtype_le _ x.property⟩
  have h : x ∈ (submodulePreimageMapHom P f W).ker ↔ y ∈ f.ker := by
    change submodulePreimageMapHom P f W x = 1 ↔ f y = 1
    have he := coe_submodulePreimageMapHom_apply P f W x
    constructor
    · intro hx
      exact he.symm.trans (congrArg Subtype.val hx)
    · intro hy
      apply Subtype.ext
      exact he.trans hy
  rw [h]
  change y ∈ f.ker ↔ (x : G) ∈ f.ker.map P.subtype
  constructor
  · exact fun hy => ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, he⟩
    have hzy : z = y := Subtype.ext (show (z : G) = (y : G) from he)
    exact hzy ▸ hz

end Erdos1160

/-- info: 'Erdos1160.submodulePreimageHom_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.submodulePreimageHom_surjective

/-- info: 'Erdos1160.submodulePreimageHom_ker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.submodulePreimageHom_ker

/-- info: 'Erdos1160.submodulePreimageMapHom_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.submodulePreimageMapHom_surjective

/-- info: 'Erdos1160.submodulePreimageMapHom_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.submodulePreimageMapHom_ker
