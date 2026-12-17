module

public import Erdos1160.ExponentTwoLayerChildren
public import Erdos1160.SparseSquareRelationKernelBound
import Erdos1160.ExponentTwoGaneaFiniteIndex
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The elementary relation layer of a group with sparse square relations
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A generating family with sparse square relations in a binary class-two
group of order `2 ^ (2 * d)` has an elementary relation layer of dimension
at most `d * d`. -/
theorem sparse_square_relation_layer_finrank_le {Q : Type*} [Group Q] [Finite Q]
    {d : ℕ} (x : Fin d → Q) (hgen : closure (Set.range x) = ⊤)
    (hcard : Nat.card Q = 2 ^ (2 * d))
    (hcenter : exponentTwoLayer (⊤ : Subgroup Q) ≤ center Q)
    (hsquares : ∀ z ∈ exponentTwoLayer (⊤ : Subgroup Q), z ^ 2 = 1)
    (hsparse : ∀ i j : Fin d, i < j → ∃ a b : ℕ,
      ⁅x i, x j⁆ = (x i ^ 2) ^ a * (x j ^ 2) ^ b) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift x).ker) ≤ d * d := by
  let F := FreeGroup (Fin d)
  let φ := FreeGroup.lift x
  let R := φ.ker
  have hφ : Function.Surjective φ :=
    MonoidHom.range_eq_top.mp (FreeGroup.range_lift_eq_closure.trans hgen)
  let : R.FiniteIndex := ⟨by
    change Nat.card (F ⧸ R) ≠ 0
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv]
    exact Nat.card_pos.ne'⟩
  let E := F ⧸ exponentTwoLayer R
  let : Finite E := finite_exponentTwoLayer_quotient R
  let q := QuotientGroup.mk' (exponentTwoLayer R)
  let π : E →* Q := QuotientGroup.lift (exponentTwoLayer R) φ (exponentTwoLayer_le R)
  have hπ : Function.Surjective π := by
    intro z
    obtain ⟨y, rfl⟩ := hφ z
    exact ⟨q y, rfl⟩
  let N := R.map q
  have hNπ : N = π.ker := by
    ext y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (exponentTwoLayer R) y
    constructor
    · rintro ⟨w, hw, heqw⟩
      rw [← heqw]
      exact MonoidHom.mem_ker.mpr (show φ w = 1 from hw)
    · intro hz
      exact mem_map_of_mem q (show z ∈ R from hz)
  have hNcenter : N ≤ center E := exponentTwoLayer_quotient_central R
  have hNorder (y : E) (hy : y ∈ N) : y ^ 2 = 1 :=
    exponentTwoLayer_quotient_square R hy
  let y (i : Fin d) := q (FreeGroup.of i)
  have hgenE : closure (Set.range y) = ⊤ := by
    change closure (Set.range (q ∘ FreeGroup.of)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
      map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hxy (i : Fin d) : π (y i) = x i := by
    change FreeGroup.lift x (FreeGroup.of i) = x i
    simp
  have hsize : Nat.card (E ⧸ N) = 2 ^ (2 * d) := by
    rw [hNπ, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv, hcard]
  have hmove : ⁅exponentTwoLayer (⊤ : Subgroup E), ⊤⁆ ≤ N := by
    apply commutator_le.mpr
    intro u hu v _
    have hu' : π u ∈ exponentTwoLayer (⊤ : Subgroup Q) := by
      rw [← map_top_of_surjective π hπ, ← exponentTwoLayer_map _ _ hπ]
      exact mem_map_of_mem π hu
    rw [hNπ, MonoidHom.mem_ker, map_commutatorElement]
    exact (show Commute (π v) (π u) from mem_center_iff.mp (hcenter hu') _).symm.commutator_eq
  have hsquare (i : Fin d) : y i ^ 2 ∈ exponentTwoLayer (⊤ : Subgroup E) :=
    square_mem_exponentTwoLayer (mem_top _)
  have hfour (i : Fin d) : y i ^ 4 ∈ N := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    rw [hNπ, MonoidHom.mem_ker, map_pow, map_pow, hxy]
    exact hsquares _ (square_mem_exponentTwoLayer (mem_top _))
  have hcommute (i j : Fin d) : Commute (y i ^ 2) (y j ^ 2) :=
    commute_of_le_exponentTwoLayer hNcenter hNorder hmove le_rfl
      ⟨_, hsquare i⟩ ⟨_, hsquare j⟩
  have hcomm (i j : Fin d) : ⁅y i ^ 2, y j⁆ ∈ N :=
    hmove (commutator_mem_commutator (hsquare i) (mem_top _))
  have hrel (i j : Fin d) (hij : i < j) : ∃ (a b : ℕ) (z : E),
      z ∈ N ∧ ⁅y i, y j⁆ = (y i ^ 2) ^ a * (y j ^ 2) ^ b * z := by
    obtain ⟨a, b, hab⟩ := hsparse i j hij
    let w := (y i ^ 2) ^ a * (y j ^ 2) ^ b
    refine ⟨a, b, w⁻¹ * ⁅y i, y j⁆, ?_, ?_⟩
    · rw [hNπ, MonoidHom.mem_ker, map_mul, map_inv, map_commutatorElement, hxy, hxy, hab]
      simp only [w, map_mul, map_pow, hxy, inv_mul_cancel]
    · exact (mul_inv_cancel_left w _).symm
  have hNsize : Nat.card N ≤ 2 ^ (d * d) :=
    card_sparse_square_relation_kernel_le y hgenE N hNcenter hNorder hsize hfour
      hcommute hcomm hrel
  have hNcard : Nat.card N = (exponentTwoLayer R).relIndex R := by
    simpa only [q, QuotientGroup.ker_mk'] using (relIndex_ker R q).symm
  let : Finite (ExponentTwoLayerSpace R) := finite_exponentTwoLayerSpace R
  let : Module.Finite (ZMod 2) (ExponentTwoLayerSpace R) := Module.Finite.of_finite
  have hpow : Nat.card (ExponentTwoLayerSpace R) ≤ 2 ^ (d * d) := by
    change (exponentTwoLayer R).relIndex R ≤ _
    exact hNcard ▸ hNsize
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hpow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

end Erdos1160

/-- info: 'Erdos1160.sparse_square_relation_layer_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sparse_square_relation_layer_finrank_le
