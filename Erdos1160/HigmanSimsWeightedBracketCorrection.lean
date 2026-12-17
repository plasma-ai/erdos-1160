module

public import Erdos1160.HigmanSimsCentralRemainder
public import Erdos1160.HigmanSimsMatchedPairCommutator

meta import Lean.Elab.Tactic.Omega

/-!
# Central bracket corrections at the next lower central cut
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The highest surviving lower central term is central in the quotient. -/
theorem simsWeightProjection_mem_center {k : ℕ} (hk : 0 < k)
    {z : G} (hz : z ∈ simsWeightSubgroup G k) :
    simsWeightProjection G (k + 1) z ∈ center (G ⧸ simsWeightSubgroup G (k + 1)) := by
  apply mem_center_iff.mpr
  intro u
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (simsWeightSubgroup G (k + 1)) u
  have hg : g ∈ simsWeightSubgroup G 1 := by
    change g ∈ (⊤ : Subgroup G)
    exact mem_top g
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (simsWeightCommutator_mem (by decide) hk (by omega) hg hz)

/-- At the next cut, the two mixed corrections are central and the
commutator between the remainders is killed. The reference can be the
transported bracket from the other realization. -/
theorem simsWeightProjection_bracketDifference {i j ξ : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hξ : 0 < ξ) (x y a b reference : G)
    (hx : x ∈ simsWeightSubgroup G i) (hy : y ∈ simsWeightSubgroup G j)
    (ha : a ∈ simsWeightSubgroup G (i + ξ)) (hb : b ∈ simsWeightSubgroup G (j + ξ)) :
    let q := simsWeightProjection G (i + j + ξ + 1)
    q ⁅x * a, y * b⁆ / q reference =
      (q ⁅x, y⁆ / q reference) * q ⁅a, y⁆ * q ⁅x, b⁆ := by
  let q := simsWeightProjection G (i + j + ξ + 1)
  have hab : Commute (q a) (q b) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (simsWeightCommutator_mem (by omega)
      (by omega) (by omega) ha hb)
  have hk : 0 < i + j + ξ := by omega
  have hay : q ⁅a, y⁆ ∈ center (G ⧸ simsWeightSubgroup G (i + j + ξ + 1)) :=
    simsWeightProjection_mem_center hk (simsWeightCommutator_mem (by omega) hj (by omega) ha hy)
  have hxb : q ⁅x, b⁆ ∈ center (G ⧸ simsWeightSubgroup G (i + j + ξ + 1)) :=
    simsWeightProjection_mem_center hk (simsWeightCommutator_mem hi (by omega) (by omega) hx hb)
  have h : q ⁅x * a, y * b⁆ = q ⁅x, y⁆ * q ⁅a, y⁆ * q ⁅x, b⁆ := by
    simpa only [map_mul, map_commutatorElement] using
      simsCommutator_mul_central_remainders (q x) (q y) (q a) (q b) hab
        (by simpa only [map_commutatorElement] using hay)
        (by simpa only [map_commutatorElement] using hxb)
  have hc := mem_center_iff.mp ((center _).mul_mem hay hxb) (q reference)⁻¹
  change q ⁅x * a, y * b⁆ / q reference =
    (q ⁅x, y⁆ / q reference) * q ⁅a, y⁆ * q ⁅x, b⁆
  calc
    _ = (q ⁅x, y⁆ * (q ⁅a, y⁆ * q ⁅x, b⁆)) * (q reference)⁻¹ := by
      rw [h, div_eq_mul_inv, mul_assoc (q ⁅x, y⁆)]
    _ = q ⁅x, y⁆ * ((q reference)⁻¹ * (q ⁅a, y⁆ * q ⁅x, b⁆)) := by
      rw [mul_assoc, ← hc]
    _ = _ := by simp only [div_eq_mul_inv, mul_assoc]

end Erdos1160.Higman
