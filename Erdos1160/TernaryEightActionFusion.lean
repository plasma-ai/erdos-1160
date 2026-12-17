module

public import Erdos1160.TernaryEightActions

import all Erdos1160.TernaryEightActions
import Erdos1160.TernaryOrderEightCertificate

/-!
# Fusion of ternary plane actions

A change of generators in the complement and a change of basis in the kernel
give an isomorphism between the corresponding semidirect products.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private abbrev chart := ternaryEightRepresentative

private def chartMatrix (r : Fin 76) : OrderEightParent (chart r).1 → TernaryColumns :=
  orderEightActionMatrix (chart r).1 (chart r).2

private theorem exists_representatives_of_ternary_eight_chart_cover {n : ℕ}
    (cover : Fin n → Fin 76)
    (hCover : ∀ r : Fin 76, ∃ j : Fin n,
      ∃ α : OrderEightParent (chart r).1 ≃* OrderEightParent (chart (cover j)).1,
      ∃ s : TernaryColumns, (∀ x : TernaryPlane, ternaryColumnsApply s x = 0 → x = 0) ∧
        ∀ x : OrderEightParent (chart r).1,
          ternaryColumnsComp (chartMatrix r x) s = ternaryColumnsComp s (chartMatrix (cover j) (α x))) :
    ∃ rep : Fin n → FiniteGrp.{0},
      ∀ (i : Fin 5) (φ : OrderEightParent i →* MulAut (Multiplicative TernaryPlane)),
        ∃ j, Nonempty (((Multiplicative TernaryPlane) ⋊[φ] (OrderEightParent i)) ≃* rep j) := by
  let (i : Fin 5) (φ : OrderEightParent i →* MulAut PlaneGroup) :
      Finite (PlaneGroup ⋊[φ] (OrderEightParent i)) :=
    Finite.of_equiv (PlaneGroup × OrderEightParent i) SemidirectProduct.equivProd.symm
  let repAction (j : Fin n) := normalizedAction (chart (cover j)).1 (chartMatrix (cover j))
  let rep (j : Fin n) := FiniteGrp.of
    (PlaneGroup ⋊[repAction j] (OrderEightParent (chart (cover j)).1))
  refine ⟨rep, ?_⟩
  intro i φ
  let t (j : Fin 3) := actionColumnsOf φ (orderEightGen i j)
  have ht (x : OrderEightParent i) : actionColumnsOf φ x = orderEightActionMatrix i t x :=
    actionColumnsOf_orderEightMatrix i φ x
  have hMul (x y : OrderEightParent i) : orderEightActionMatrix i t (x * y) =
      ternaryColumnsComp (orderEightActionMatrix i t x) (orderEightActionMatrix i t y) := by
    rw [← ht (x * y), ← ht x, ← ht y, actionColumnsOf_mul]
  have hValid : TernaryEightValid i t := by
    unfold TernaryEightValid
    exact ⟨(ht 1).symm.trans (actionColumnsOf_one φ), hMul⟩
  have hGen (j : Fin 3) : orderEightActionMatrix i t (orderEightGen i j) = t j :=
    (ht (orderEightGen i j)).symm
  obtain ⟨r, hI, s, hs, h⟩ := ternaryEightCoverage i t hValid hGen
  change (chart r).1 = i at hI
  subst i
  obtain ⟨ψ, hψ, ⟨e⟩⟩ := conjugate_action_columns φ (chartMatrix r) s hs (by
    intro x
    rw [ht x]
    exact h x)
  obtain ⟨j, α, u, hu, hα⟩ := hCover r
  let χ := ψ.comp α.symm.toMonoidHom
  have eχ : (PlaneGroup ⋊[ψ] (OrderEightParent (chart r).1)) ≃*
      PlaneGroup ⋊[χ] (OrderEightParent (chart (cover j)).1) := by
    apply SemidirectProduct.congr (MulEquiv.refl PlaneGroup) α
    intro x
    apply MulEquiv.ext
    intro v
    change ψ x v = ψ (α.symm (α x)) v
    rw [α.symm_apply_apply]
  obtain ⟨ρ, hρ, ⟨eρ⟩⟩ := conjugate_action_columns χ (chartMatrix (cover j)) u hu (by
    intro x
    change ternaryColumnsComp (actionColumnsOf ψ (α.symm x)) u = _
    rw [hψ]
    simpa only [α.apply_symm_apply] using hα (α.symm x))
  have hr := normalizedAction_eq (chart (cover j)).1 (chartMatrix (cover j)) ρ hρ
  refine ⟨j, ?_⟩
  change Nonempty (_ ≃* (PlaneGroup ⋊[repAction j] (OrderEightParent (chart (cover j)).1)))
  change repAction j = ρ at hr
  rw [hr]
  exact ⟨e.trans (eχ.trans eρ)⟩

/-- Least existing representative index in every fused class. -/
private def ternaryEightFusionTargets : Fin 30 → Fin 76 :=
  ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 18, 19, 39, 40, 54, 55, 58, 59, 60, 61, 62, 63, 65, 66, 69, 71, 72]

/-- Fused class index, source relabeling, and target change-of-basis code. -/
private def ternaryEightFusionRows : Fin 76 → Fin 30 × (Fin 8 → Fin 8) × Fin 81 :=
  ![
    (0, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (1, ![0, 1, 2, 3, 4, 5, 6, 7], 13),
    (1, ![0, 5, 2, 7, 4, 1, 6, 3], 16),
    (2, ![0, 1, 2, 3, 4, 5, 6, 7], 15),
    (3, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (4, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (5, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (6, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (7, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (8, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (9, ![0, 1, 2, 3, 4, 5, 6, 7], 15),
    (9, ![0, 1, 2, 3, 6, 7, 4, 5], 15),
    (5, ![0, 5, 2, 7, 4, 1, 6, 3], 12),
    (10, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (11, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (6, ![0, 5, 2, 7, 4, 1, 6, 3], 15),
    (12, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (11, ![0, 5, 2, 7, 4, 1, 6, 3], 12),
    (13, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (14, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (13, ![0, 1, 2, 3, 5, 4, 7, 6], 12),
    (14, ![0, 1, 2, 3, 5, 4, 7, 6], 12),
    (14, ![0, 1, 4, 5, 2, 3, 6, 7], 12),
    (14, ![0, 1, 4, 5, 7, 6, 3, 2], 12),
    (14, ![0, 1, 4, 5, 3, 2, 7, 6], 12),
    (14, ![0, 1, 4, 5, 6, 7, 2, 3], 12),
    (13, ![0, 1, 3, 2, 4, 5, 7, 6], 12),
    (14, ![0, 1, 3, 2, 4, 5, 7, 6], 12),
    (13, ![0, 1, 3, 2, 5, 4, 6, 7], 12),
    (14, ![0, 1, 3, 2, 5, 4, 6, 7], 12),
    (14, ![0, 1, 5, 4, 2, 3, 7, 6], 12),
    (14, ![0, 1, 5, 4, 7, 6, 2, 3], 12),
    (14, ![0, 1, 5, 4, 3, 2, 6, 7], 12),
    (14, ![0, 1, 5, 4, 6, 7, 3, 2], 12),
    (13, ![0, 3, 1, 2, 4, 7, 5, 6], 12),
    (14, ![0, 3, 1, 2, 4, 7, 5, 6], 12),
    (13, ![0, 3, 1, 2, 5, 6, 4, 7], 12),
    (14, ![0, 3, 1, 2, 5, 6, 4, 7], 12),
    (13, ![0, 3, 5, 6, 1, 2, 4, 7], 12),
    (15, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (16, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (14, ![0, 3, 5, 6, 1, 2, 4, 7], 12),
    (16, ![0, 1, 4, 5, 2, 3, 6, 7], 12),
    (16, ![0, 1, 4, 5, 6, 7, 2, 3], 12),
    (14, ![0, 5, 1, 4, 2, 7, 3, 6], 12),
    (14, ![0, 5, 1, 4, 7, 2, 6, 3], 12),
    (14, ![0, 5, 1, 4, 3, 6, 2, 7], 12),
    (14, ![0, 5, 1, 4, 6, 3, 7, 2], 12),
    (14, ![0, 5, 3, 6, 1, 4, 2, 7], 12),
    (16, ![0, 4, 1, 5, 2, 6, 3, 7], 12),
    (16, ![0, 4, 1, 5, 6, 2, 7, 3], 12),
    (14, ![0, 5, 6, 3, 1, 4, 7, 2], 12),
    (16, ![0, 4, 5, 1, 2, 6, 7, 3], 12),
    (16, ![0, 4, 5, 1, 6, 2, 3, 7], 12),
    (17, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (18, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (17, ![0, 1, 2, 3, 5, 6, 7, 4], 12),
    (18, ![0, 1, 2, 3, 5, 6, 7, 4], 12),
    (19, ![0, 1, 2, 3, 4, 5, 6, 7], 28),
    (20, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (21, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (22, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (23, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (24, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (24, ![0, 1, 2, 3, 5, 6, 7, 4], 12),
    (25, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (26, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (25, ![0, 1, 2, 3, 5, 6, 7, 4], 12),
    (26, ![0, 1, 2, 3, 5, 6, 7, 4], 12),
    (27, ![0, 1, 2, 3, 4, 5, 6, 7], 28),
    (25, ![0, 5, 2, 7, 1, 4, 3, 6], 12),
    (28, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (29, ![0, 1, 2, 3, 4, 5, 6, 7], 12),
    (26, ![0, 5, 2, 7, 1, 4, 3, 6], 12),
    (29, ![0, 4, 2, 6, 1, 7, 3, 5], 12),
    (29, ![0, 4, 2, 6, 5, 1, 7, 3], 12)
  ]

private def TernaryEightFusionChecks (r : Fin 76) : Prop :=
  let row := ternaryEightFusionRows r
  let target := ternaryEightFusionTargets row.1
  let f := row.2.1
  let u := decodeTernaryColumns row.2.2
  (∀ x y : Fin 8, f x = f y → x = y) ∧
    (∀ x y : Fin 8, f (parentMul (chart r).1 x y) =
      parentMul (chart target).1 (f x) (f y)) ∧
    (∀ x : TernaryPlane, ternaryColumnsApply u x = 0 → x = 0) ∧
    ∀ x : Fin 8, ternaryColumnsComp (chartMatrix r x) u =
      ternaryColumnsComp u (chartMatrix target (f x))

private instance (r : Fin 76) : Decidable (TernaryEightFusionChecks r) := by
  unfold TernaryEightFusionChecks
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ternary_eight_fusion_checks : ∀ r : Fin 76, TernaryEightFusionChecks r := by
  decide +kernel

/-- Thirty group models cover the semidirect products of the ternary plane by
all five groups of order eight. -/
theorem exists_representatives_ternary_plane_eight_action_orbits :
    ∃ rep : Fin 30 → FiniteGrp.{0},
      ∀ (i : Fin 5) (φ : OrderEightParent i →* MulAut (Multiplicative TernaryPlane)),
        ∃ j, Nonempty (((Multiplicative TernaryPlane) ⋊[φ] (OrderEightParent i)) ≃* rep j) := by
  apply exists_representatives_of_ternary_eight_chart_cover ternaryEightFusionTargets
  intro r
  let row := ternaryEightFusionRows r
  let j := row.1
  let f : OrderEightParent (chart r).1 → OrderEightParent (chart (ternaryEightFusionTargets j)).1 :=
    row.2.1
  have h := ternary_eight_fusion_checks r
  have hf : Function.Injective f := fun x y hx => h.1 x y hx
  let α : OrderEightParent (chart r).1 ≃* OrderEightParent (chart (ternaryEightFusionTargets j)).1 :=
    { Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩ with map_mul' := h.2.1 }
  exact ⟨j, α, decodeTernaryColumns row.2.2, h.2.2.1, h.2.2.2⟩

/--
info: 'Erdos1160.exists_representatives_ternary_plane_eight_action_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_representatives_ternary_plane_eight_action_orbits

end Erdos1160
