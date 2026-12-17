module

public import Erdos1160.RadicalFreeSocle
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.Commutator.Basic

/-!
# Minimal normal subgroups of a product of nonabelian simple groups

A suitable singleton commutator gives a nontrivial element of a normal
subgroup confined to one coordinate. Simplicity then gives the entire
coordinate factor.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1160

variable {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]

private theorem mulSingle_range_normal (i : ι) : (MonoidHom.mulSingle G i).range.Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ g
  refine ⟨g i * a * (g i)⁻¹, ?_⟩
  funext j
  change Pi.mulSingle i (g i * a * (g i)⁻¹) j = g j * Pi.mulSingle i a j * (g j)⁻¹
  by_cases hij : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne hij, mul_one, mul_inv_cancel]

private theorem mulSingle_range_ne_bot (i : ι) [Nontrivial (G i)] :
    (MonoidHom.mulSingle G i).range ≠ ⊥ := by
  obtain ⟨a, ha⟩ := exists_ne (1 : G i)
  intro h
  have hm : MonoidHom.mulSingle G i a ∈ (MonoidHom.mulSingle G i).range := ⟨a, rfl⟩
  rw [h, Subgroup.mem_bot] at hm
  exact ha (by simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, Pi.one_apply]
    using congrFun hm i)

/-- Distinct coordinates have distinct singleton ranges. -/
theorem mulSingle_range_injective [∀ i, Nontrivial (G i)] :
    Function.Injective (fun i => (MonoidHom.mulSingle G i).range) := by
  intro i j h
  by_contra hij
  obtain ⟨a, ha⟩ := exists_ne (1 : G i)
  have hm : MonoidHom.mulSingle G i a ∈ (MonoidHom.mulSingle G i).range := ⟨a, rfl⟩
  change (MonoidHom.mulSingle G i).range = (MonoidHom.mulSingle G j).range at h
  rw [h] at hm
  obtain ⟨b, hab⟩ := hm
  exact ha (by simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hij] using (congrFun hab i).symm)

variable [∀ i, IsSimpleGroup (G i)]

/-- A nontrivial normal subgroup of a product of centerless simple groups contains
a coordinate factor. -/
theorem exists_mulSingle_range_le_of_nontrivial_normal
    (hcenter : ∀ i, Subgroup.center (G i) = ⊥)
    (N : Subgroup (∀ i, G i)) [hN : N.Normal] (hne : N ≠ ⊥) :
    ∃ i, (MonoidHom.mulSingle G i).range ≤ N := by
  obtain ⟨x, hx, hxne⟩ := N.bot_or_exists_ne_one.resolve_left hne
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 1 := by
    by_contra! h
    exact hxne (funext h)
  have hxc : x i ∉ Subgroup.center (G i) := by
    rwa [hcenter i, Subgroup.mem_bot]
  obtain ⟨y, hy⟩ : ∃ y : G i, ⁅y, x i⁆ ≠ 1 := by
    by_contra! h
    exact hxc (Subgroup.mem_center_iff.mpr fun y => commutatorElement_eq_one_iff_mul_comm.mp (h y))
  let s := MonoidHom.mulSingle G i
  have hcomm : s ⁅y, x i⁆ = ⁅s y, x⁆ := by
    funext j
    change Pi.mulSingle i ⁅y, x i⁆ j = ⁅Pi.mulSingle i y j, x j⁆
    by_cases hij : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same]
    · simp only [Pi.mulSingle_eq_of_ne hij, commutatorElement_one_left]
  have hmem : ⁅y, x i⁆ ∈ N.comap s := by
    change s ⁅y, x i⁆ ∈ N
    rw [hcomm, commutatorElement_def]
    exact N.mul_mem (hN.conj_mem x hx (s y)) (N.inv_mem hx)
  let : (N.comap s).Normal := hN.comap s
  have htop : N.comap s = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap s)).resolve_left ?_
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hy hmem
  refine ⟨i, ?_⟩
  rintro _ ⟨a, rfl⟩
  change a ∈ N.comap s
  rw [htop]
  exact Subgroup.mem_top a

/-- The image of a simple coordinate is a minimal nontrivial normal subgroup
of the whole product. -/
theorem mulSingle_range_isMinimalNormal (i : ι) :
    IsMinimalNormalSubgroup (MonoidHom.mulSingle G i).range := by
  let s := MonoidHom.mulSingle G i
  refine ⟨⟨mulSingle_range_normal G i, mulSingle_range_ne_bot G i⟩, ?_⟩
  intro N hN hle
  let : (N.comap s).Normal := hN.1.comap s
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap s) with hbot | htop
  · exfalso
    apply hN.2
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨a, rfl⟩ := hle hx
    have ha : a ∈ N.comap s := hx
    rw [hbot, Subgroup.mem_bot] at ha
    rw [Subgroup.mem_bot, ha, map_one]
  · rintro _ ⟨a, rfl⟩
    change a ∈ N.comap s
    rw [htop]
    exact Subgroup.mem_top a

/-- The minimal nontrivial normal subgroups of a product of nonabelian simple
groups are precisely the singleton coordinate ranges. -/
theorem isMinimalNormalSubgroup_pi_iff_mulSingle_range
    (hNonabelian : ∀ i, ¬IsMulCommutative (G i)) (N : Subgroup (∀ i, G i)) :
    IsMinimalNormalSubgroup N ↔ ∃ i, N = (MonoidHom.mulSingle G i).range := by
  constructor
  · intro hN
    have hcenter (i : ι) : Subgroup.center (G i) = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (G i))).resolve_right
        (fun h => hNonabelian i (Subgroup.center_eq_top_iff.mp h))
    let : N.Normal := hN.prop.1
    obtain ⟨i, hi⟩ := exists_mulSingle_range_le_of_nontrivial_normal G hcenter N hN.prop.2
    exact ⟨i, hN.eq_of_ge (mulSingle_range_isMinimalNormal G i).prop hi⟩
  · rintro ⟨i, rfl⟩
    exact mulSingle_range_isMinimalNormal G i

end Erdos1160

/-- info: 'Erdos1160.isMinimalNormalSubgroup_pi_iff_mulSingle_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isMinimalNormalSubgroup_pi_iff_mulSingle_range
