module

public import Erdos1160.PiSimpleMinimalNormal
public import Mathlib.Algebra.Group.End

/-!
# Coordinate permutations of a product of nonabelian simple groups

Automorphisms permute the minimal nontrivial normal subgroups. The singleton
ranges identify those subgroups with the coordinates of the product.
-/

@[expose] public section

namespace Erdos1160

private theorem isMinimalNormalSubgroup_map_iff {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (N : Subgroup A) :
    IsMinimalNormalSubgroup (N.map e.toMonoidHom) ↔ IsMinimalNormalSubgroup N := by
  have hprop (M : Subgroup A) :
      (M.map e.toMonoidHom).Normal ∧ M.map e.toMonoidHom ≠ ⊥ ↔ M.Normal ∧ M ≠ ⊥ :=
    and_congr (MulEquiv.normal_map_iff (f := e))
      (not_congr (Subgroup.map_eq_bot_iff_of_injective M e.injective))
  constructor
  · intro h
    refine ⟨(hprop N).mp h.prop, ?_⟩
    intro M hM hMN
    exact e.mapSubgroup.le_iff_le.mp
      (h.le_of_le ((hprop M).mpr hM) (e.mapSubgroup.monotone hMN))
  · intro h
    refine ⟨(hprop N).mpr h.prop, ?_⟩
    intro M hM hMN
    obtain ⟨K, rfl⟩ := e.mapSubgroup.surjective M
    exact e.mapSubgroup.monotone
      (h.le_of_le ((hprop K).mp hM) (e.mapSubgroup.le_iff_le.mp hMN))

private def minimalNormalPerm (A : Type*) [Group A] :
    MulAut A →* Equiv.Perm {N : Subgroup A // IsMinimalNormalSubgroup N} where
  toFun e := e.mapSubgroup.toEquiv.subtypeEquiv fun N =>
    (isMinimalNormalSubgroup_map_iff e N).symm
  map_one' := Equiv.ext fun N => Subtype.ext (Subgroup.map_id N.val)
  map_mul' e f := Equiv.ext fun N =>
    Subtype.ext (N.val.map_map e.toMonoidHom f.toMonoidHom).symm

variable {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, IsSimpleGroup (G i)] (hNonabelian : ∀ i, ¬IsMulCommutative (G i))

private noncomputable def piSimpleCoordinates :
    ι ≃ {N : Subgroup (∀ i, G i) // IsMinimalNormalSubgroup N} :=
  Equiv.ofBijective
    (fun i => ⟨(MonoidHom.mulSingle G i).range, mulSingle_range_isMinimalNormal G i⟩) (by
      constructor
      · intro i j h
        let : ∀ i, Nontrivial (G i) := fun i => (inferInstance : IsSimpleGroup (G i)).toNontrivial
        exact mulSingle_range_injective G (congrArg Subtype.val h)
      · intro N
        obtain ⟨i, hi⟩ :=
          (isMinimalNormalSubgroup_pi_iff_mulSingle_range G hNonabelian N.val).mp N.property
        exact ⟨i, Subtype.ext hi.symm⟩)

/-- Automorphisms of a product of nonabelian simple groups permute the coordinates. -/
@[no_expose]
noncomputable def piSimpleCoordinatePerm : MulAut (∀ i, G i) →* Equiv.Perm ι :=
  ((piSimpleCoordinates G hNonabelian).symm.permCongrHom.toMonoidHom).comp
    (minimalNormalPerm (∀ i, G i))

/-- The coordinate permutation records the image of each singleton range. -/
theorem piSimpleCoordinatePerm_apply (e : MulAut (∀ i, G i)) (i : ι) :
    (MonoidHom.mulSingle G i).range.map e.toMonoidHom =
      (MonoidHom.mulSingle G (piSimpleCoordinatePerm G hNonabelian e i)).range := by
  let c := piSimpleCoordinates G hNonabelian
  let p := minimalNormalPerm (∀ i, G i) e
  exact (congrArg Subtype.val (c.apply_symm_apply (p (c i)))).symm

/-- An automorphism induces the identity permutation exactly when it preserves
every singleton range. -/
theorem mem_piSimpleCoordinatePerm_ker_iff (e : MulAut (∀ i, G i)) :
    e ∈ (piSimpleCoordinatePerm G hNonabelian).ker ↔
      ∀ i, (MonoidHom.mulSingle G i).range.map e.toMonoidHom =
        (MonoidHom.mulSingle G i).range := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i
    have hi : piSimpleCoordinatePerm G hNonabelian e i = i :=
      congrArg (fun σ : Equiv.Perm ι => σ i) h
    exact (piSimpleCoordinatePerm_apply G hNonabelian e i).trans
      (congrArg (fun j => (MonoidHom.mulSingle G j).range) hi)
  · intro h
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.one_apply]
    let : ∀ i, Nontrivial (G i) := fun i => (inferInstance : IsSimpleGroup (G i)).toNontrivial
    apply mulSingle_range_injective G
    exact (piSimpleCoordinatePerm_apply G hNonabelian e i).symm.trans (h i)

end Erdos1160

/-- info: 'Erdos1160.mem_piSimpleCoordinatePerm_ker_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mem_piSimpleCoordinatePerm_ker_iff
