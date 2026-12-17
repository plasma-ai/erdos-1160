module

public import Erdos1160.RadicalFreeSocle
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Order.SupIndep

import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Products of centerless minimal normal subgroups

Distinct minimal nontrivial normal subgroups commute. If each is centerless,
its intersection with the supremum of all other factors is trivial.
-/

@[expose] public section

namespace Erdos1160

/-- Distinct minimal nontrivial normal subgroups centralize each other. -/
theorem IsMinimalNormalSubgroup.le_centralizer_of_ne {G : Type*} [Group G]
    {N M : Subgroup G} (hN : IsMinimalNormalSubgroup N) (hM : IsMinimalNormalSubgroup M)
    (hne : N ≠ M) : N ≤ Subgroup.centralizer (M : Set G) := by
  let : N.Normal := hN.prop.1
  let : M.Normal := hM.prop.1
  have hdisjoint : Disjoint N M := by
    rw [disjoint_iff_inf_le, le_bot_iff]
    by_contra hNM
    have heq : N ⊓ M = N := hN.eq_of_le ⟨inferInstance, hNM⟩ inf_le_left
    have hle : N ≤ M := calc
      N = N ⊓ M := heq.symm
      _ ≤ M := inf_le_right
    exact hne (hM.eq_of_le hN.prop hle)
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (Subgroup.commutator_eq_bot_of_disjoint hdisjoint)

/-- The product of a finite family of distinct centerless minimal nontrivial
normal subgroups is isomorphic to their supremum. -/
noncomputable def minimalNormalPiMulEquivISup {G ι : Type*} [Group G] [Finite ι]
    (H : ι → Subgroup G) (hinj : Function.Injective H)
    (hmin : ∀ i, IsMinimalNormalSubgroup (H i))
    (hcenter : ∀ i, Subgroup.center (H i) = ⊥) :
    (∀ i, H i) ≃* ↥(⨆ i, H i) := by
  classical
  letI := Fintype.ofFinite ι
  have hcentral : Pairwise (fun i j => H j ≤ Subgroup.centralizer (H i : Set G)) := by
    intro i j hij
    exact (hmin j).le_centralizer_of_ne (hmin i) (fun heq => hij (hinj heq).symm)
  have hcomm : Pairwise (fun i j => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y) := by
    intro i j hij x y hx hy
    exact Subgroup.mem_centralizer_iff.mp (hcentral hij hy) x hx
  have hind : iSupIndep H := by
    intro i
    apply Subgroup.disjoint_def.mpr
    intro x hx hy
    have hle : (⨆ (j) (_ : j ≠ i), H j) ≤ Subgroup.centralizer (H i : Set G) :=
      iSup_le fun j => iSup_le fun hji => hcentral (Ne.symm hji)
    have hz : (⟨x, hx⟩ : H i) ∈ Subgroup.center (H i) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply Subtype.ext
      exact Subgroup.mem_centralizer_iff.mp (hle hy) (y : G) y.property
    rw [hcenter i, Subgroup.mem_bot] at hz
    exact congrArg (fun y : H i => (y : G)) hz
  exact (MonoidHom.ofInjective
      (Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := hcomm) hind)).trans
    (MulEquiv.subgroupCongr (Subgroup.noncommPiCoprod_range (hcomm := hcomm)))

/-- The socle of a finite group with trivial solvable radical is the product
of its minimal nontrivial normal subgroups. -/
noncomputable def minimalNormalPiMulEquivSocle {G : Type*} [Group G] [Finite G]
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    (∀ N : {N : Subgroup G // IsMinimalNormalSubgroup N}, (N.val : Subgroup G)) ≃* socle G := by
  let I := {N : Subgroup G // IsMinimalNormalSubgroup N}
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun N : Subgroup G => (N : Set G)) SetLike.coe_injective
  let H : I → Subgroup G := Subtype.val
  have hcenter (N : I) : Subgroup.center (H N) = ⊥ := by
    let : (H N).Normal := N.property.prop.1
    exact center_eq_bot_of_normal_of_radical_free hrad (H N)
  have hsup : (⨆ N, H N) = socle G := by
    apply le_antisymm
    · exact iSup_le fun N => N.property.le_socle
    · exact sSup_le fun N hN => le_iSup H ⟨N, hN⟩
  exact (minimalNormalPiMulEquivISup H Subtype.val_injective
    (fun N => N.property) hcenter).trans (MulEquiv.subgroupCongr hsup)

end Erdos1160

/-- info: 'Erdos1160.minimalNormalPiMulEquivSocle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.minimalNormalPiMulEquivSocle
