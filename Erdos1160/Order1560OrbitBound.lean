module

public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Fixed points of a noncentralizing Sylow thirteen normalizer

Off its own point, the Sylow thirteen subgroup acts freely. An element
of its normalizer that acts nontrivially on it can fix at most one
point from each of those orbits.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- A subgroup of the Sylow thirteen normalizer which does not centralize
it fixes at most four points in the action of degree forty. -/
theorem order1560_sylow_three_fixedPoints_le_four {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 13)] (P : Sylow 13 G) (hP : Nat.card P = 13)
    (h40 : Nat.card (Sylow 13 G) = 40) (L : Subgroup G)
    (hL : L ≤ Subgroup.normalizer (P : Set G))
    (hNC : ¬ L ≤ Subgroup.centralizer (P : Set G)) :
    Nat.card (fixedPoints L (Sylow 13 G)) ≤ 4 := by
  classical
  let : Fact (Nat.card P).Prime := ⟨hP.symm ▸ (Fact.out : Nat.Prime 13)⟩
  obtain ⟨z, hz, hzc⟩ : ∃ z : G, z ∈ L ∧ z ∉ Subgroup.centralizer (P : Set G) := by
    by_contra h
    apply hNC
    intro z hz
    by_contra hzc
    exact h ⟨z, hz, hzc⟩
  let C := (Subgroup.centralizer ({z} : Set G)).subgroupOf (P : Subgroup G)
  have hC : C = ⊥ := by
    apply C.eq_bot_or_eq_top_of_prime_card.resolve_right
    intro htop
    apply hzc
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have h : (⟨a, ha⟩ : P) ∈ C := by
      rw [htop]
      exact Subgroup.mem_top _
    change a ∈ Subgroup.centralizer ({z} : Set G) at h
    exact (Subgroup.mem_centralizer_iff.mp h z (Set.mem_singleton z)).symm
  have hstab (Q : Sylow 13 G) (hQ : Q ≠ P) : stabilizer P Q = ⊥ := by
    apply (stabilizer P Q).eq_bot_or_eq_top_of_prime_card.resolve_right
    intro htop
    have hQfix : Q ∈ fixedPoints P (Sylow 13 G) := by
      refine mem_fixedPoints.mpr fun a => mem_stabilizer_iff.mp ?_
      rw [htop]
      exact Subgroup.mem_top a
    exact hQ (Sylow.ext (P.3 Q.2 (P.isPGroup'.sylow_mem_fixedPoints_iff.mp hQfix)))
  have hfree {Q : Sylow 13 G} (hQ : Q ≠ P) (a b : P) (h : a • Q = b • Q) : a = b := by
    have hab : b⁻¹ * a ∈ stabilizer P Q := by
      apply mem_stabilizer_iff.mpr
      rw [mul_smul, h, inv_smul_smul]
    rw [hstab Q hQ, Subgroup.mem_bot] at hab
    exact (inv_mul_eq_one.mp hab).symm
  let F := fixedPoints L (Sylow 13 G)
  let p₀ : F := ⟨P, mem_fixedPoints.mpr fun a =>
    Sylow.smul_eq_iff_mem_normalizer.mpr (hL a.property)⟩
  let D := ({p₀} : Set F)ᶜ
  let f : P × D → Sylow 13 G := fun a => a.1 • a.2.val.val
  have hf : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    let c : P := b⁻¹ * a
    have hxy : c • x.val.val = y.val.val := by
      change a • x.val.val = b • y.val.val at h
      change (b⁻¹ * a) • x.val.val = y.val.val
      rw [mul_smul, h, inv_smul_smul]
    have hxP : x.val.val ≠ P := fun hx =>
      x.property (Set.mem_singleton_iff.mpr (Subtype.ext hx))
    let d : P := ⟨z * (c : G) * z⁻¹,
      (Subgroup.mem_normalizer_iff.mp (hL hz) (c : G)).mp c.property⟩
    have hxz : z⁻¹ • x.val.val = x.val.val :=
      mem_fixedPoints.mp x.val.property ⟨z⁻¹, L.inv_mem hz⟩
    have hyz : z • y.val.val = y.val.val :=
      mem_fixedPoints.mp y.val.property ⟨z, hz⟩
    have hdxy : d • x.val.val = y.val.val := by
      change (z * (c : G) * z⁻¹) • x.val.val = y.val.val
      rw [mul_smul, mul_smul, hxz]
      change z • (c • x.val.val) = y.val.val
      rw [hxy, hyz]
    have hdc : d = c := hfree hxP d c (hdxy.trans hxy.symm)
    have hcC : c ∈ C := by
      change (c : G) ∈ Subgroup.centralizer ({z} : Set G)
      apply Subgroup.mem_centralizer_iff.mpr
      intro u hu
      obtain rfl := Set.mem_singleton_iff.mp hu
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hdc)
    have hc : c = 1 := by simpa only [hC, Subgroup.mem_bot] using hcC
    have hba : b = a := inv_mul_eq_one.mp hc
    have hxy' : x.val.val = y.val.val := by simpa only [hc, one_smul] using hxy
    exact Prod.ext hba.symm (Subtype.ext (Subtype.ext hxy'))
  have hcount := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, hP, h40] at hcount
  have hsum := Set.ncard_add_ncard_compl ({p₀} : Set F)
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hsum
  change 1 + Nat.card D = Nat.card F at hsum
  change Nat.card F ≤ 4
  omega

/-- info: 'Erdos1160.order1560_sylow_three_fixedPoints_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1560_sylow_three_fixedPoints_le_four

end Erdos1160
