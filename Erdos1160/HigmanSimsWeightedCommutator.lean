module

public import Mathlib.GroupTheory.Nilpotent

meta import Lean.Elab.Tactic.Omega

/-!
# Weight bounds and commutators of generating sets
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem simsTripleCommutator_le_of_rotate (A B C N : Subgroup G) [N.Normal]
    (h₀ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₁ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  have hz₀ : (⁅⁅B, C⁆, A⁆ : Subgroup G).map q = ⊥ := by
    rwa [Subgroup.map_eq_bot_iff, hker]
  have hz₁ : (⁅⁅C, A⁆, B⁆ : Subgroup G).map q = ⊥ := by
    rwa [Subgroup.map_eq_bot_iff, hker]
  simp only [Subgroup.map_commutator] at hz₀ hz₁
  have hz : (⁅⁅A, B⁆, C⁆ : Subgroup G).map q = ⊥ := by
    simpa only [Subgroup.map_commutator] using commutator_commutator_eq_bot_of_rotate hz₀ hz₁
  rwa [← hker, ← Subgroup.map_eq_bot_iff]

/-- Terms of the ordinary lower central series have additive commutator weight.
Mathlib indexes the ambient group by zero. -/
theorem simsLowerCentralSeries_commutator_le (a b : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries a, (⊤ : Subgroup G).lowerCentralSeries b⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    rw [lowerCentralSeries_zero, Nat.zero_add, lowerCentralSeries_succ,
      commutator_comm (⊤ : Subgroup G)]
  | succ a ih =>
    let L := (⊤ : Subgroup G).lowerCentralSeries
    change ⁅⁅L a, ⊤⁆, L b⁆ ≤ L (a + 1 + b + 1)
    apply simsTripleCommutator_le_of_rotate
    · rw [commutator_comm (⊤ : Subgroup G) (L b), ← lowerCentralSeries_succ,
        commutator_comm (L (b + 1)) (L a)]
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (b + 1)
    · rw [commutator_comm (L b) (L a)]
      calc
        ⁅⁅L a, L b⁆, (⊤ : Subgroup G)⁆ ≤ ⁅L (a + b + 1), (⊤ : Subgroup G)⁆ :=
          commutator_mono_left (ih b)
        _ = L (a + 1 + b + 1) := by
          change L (a + b + 1 + 1) = _
          congr 1
          omega

/-- The ordinary lower central series in positive weight indexing. -/
abbrev simsWeightSubgroup (G : Type*) [Group G] (i : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries (i - 1)

theorem simsWeightSubgroup_antitone : Antitone (simsWeightSubgroup G) :=
  fun _ _ h => (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.sub_le_sub_right h 1)

theorem simsWeightSubgroup_commutator_le {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ⁅simsWeightSubgroup G i, simsWeightSubgroup G j⁆ ≤ simsWeightSubgroup G (i + j) := by
  have h : (i - 1) + (j - 1) + 1 = i + j - 1 := by omega
  simpa only [simsWeightSubgroup, h] using
    (simsLowerCentralSeries_commutator_le (G := G) (i - 1) (j - 1))

private theorem simsNormalizer_conj_mem (D : Subgroup G) {g t : G}
    (hg : g ∈ normalizer (D : Set G)) (ht : t ∈ D) : g * t * g⁻¹ ∈ D :=
  (mem_normalizer_iff.mp hg t).mp ht

private theorem simsCommutator_mem_of_closure_left (D : Subgroup G) (s : Set G)
    (hs : closure s ≤ normalizer (D : Set G)) {g h : G}
    (hg : g ∈ closure s) (hgen : ∀ u ∈ s, ⁅u, h⁆ ∈ D) : ⁅g, h⁆ ∈ D := by
  induction hg using Subgroup.closure_induction with
  | mem u hu => exact hgen u hu
  | one => simp
  | mul x y hx _ hxh hyh =>
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact D.mul_mem (simsNormalizer_conj_mem D (hs hx) hyh) hxh
  | inv x hx hxh =>
    have hy : ⁅h, x⁆ ∈ D := by simpa only [commutatorElement_inv] using D.inv_mem hxh
    rw [commutatorElement_inv_left]
    simpa only [inv_inv] using
      simsNormalizer_conj_mem D ((normalizer (D : Set G)).inv_mem (hs hx)) hy

/-- Membership of generating commutators extends to the generated subgroups
if the generators normalize the target. -/
theorem simsCommutator_closure_le_of_normalizer (D : Subgroup G) (s t : Set G)
    (hs : s ⊆ normalizer (D : Set G)) (ht : t ⊆ normalizer (D : Set G))
    (hgen : ∀ x ∈ s, ∀ y ∈ t, ⁅x, y⁆ ∈ D) : ⁅closure s, closure t⁆ ≤ D := by
  have hsn : closure s ≤ normalizer (D : Set G) := by rwa [closure_le]
  have htn : closure t ≤ normalizer (D : Set G) := by rwa [closure_le]
  apply commutator_le.mpr
  intro x hx y hy
  apply simsCommutator_mem_of_closure_left D s hsn hx
  intro u hu
  have hyu : ⁅y, u⁆ ∈ D := by
    apply simsCommutator_mem_of_closure_left D t htn hy
    intro v hv
    simpa only [commutatorElement_inv] using D.inv_mem (hgen u hu v hv)
  simpa only [commutatorElement_inv] using D.inv_mem hyu

end Erdos1160.Higman
