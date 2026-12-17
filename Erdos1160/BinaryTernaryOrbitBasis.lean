module

public import Erdos1160.BinaryTernaryFrattiniGenerators
import all Erdos1160.BinaryTernaryInvariantPlanes
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Orbit bases for fixed-point-free binary rotations

A binary rotation of order three has a basis consisting of a vector and
its rotated image in each invariant plane. The orbit seeds lift to group
generators together with a basis of the fixed Frattini space.
-/

@[expose] public section

namespace Erdos1160

open Submodule

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private def orbitPairCoordinates (a : V ≃ₗ[ZMod 2] V) {k : ℕ} (seeds : Fin k → V)
    (i : Fin k × Fin 2) : V :=
  if i.2 = 0 then seeds i.1 else a (seeds i.1)

private theorem orbitPairCoordinates_cons (a : V ≃ₗ[ZMod 2] V) {k : ℕ} (x : V)
    (seeds : Fin k → V) :
    span (ZMod 2) (Set.range (orbitPairCoordinates a (Fin.cons x seeds))) =
      (orbitPlaneMap a x).range ⊔ span (ZMod 2) (Set.range (orbitPairCoordinates a seeds)) := by
  let A := (orbitPlaneMap a x).range
  let L := span (ZMod 2) (Set.range (orbitPairCoordinates a seeds))
  let S := span (ZMod 2) (Set.range (orbitPairCoordinates a (Fin.cons x seeds)))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.cases with
    | zero =>
      apply (le_sup_left : A ≤ A ⊔ L)
      by_cases hj : j = 0
      · exact ⟨(1, 0), by simp [orbitPlaneMap, orbitPairCoordinates, hj]⟩
      · exact ⟨(0, 1), by simp [orbitPlaneMap, orbitPairCoordinates, hj]⟩
    | succ i =>
      apply (le_sup_right : L ≤ A ⊔ L)
      exact subset_span ⟨(i, j), by simp [orbitPairCoordinates]⟩
  · apply sup_le
    · have hx : x ∈ S := subset_span ⟨(0, 0), by simp [orbitPairCoordinates]⟩
      have hx' : a x ∈ S := subset_span ⟨(0, 1), by simp [orbitPairCoordinates]⟩
      rintro _ ⟨⟨u, v⟩, rfl⟩
      exact S.add_mem (S.smul_mem u hx) (S.smul_mem v hx')
    · apply span_le.mpr
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact subset_span ⟨(i.succ, j), by simp [orbitPairCoordinates]⟩

variable [Module.Finite (ZMod 2) V]

private theorem exists_ternary_orbit_pair_coordinates (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfix : ∀ x : V, a x = x → x = 0) (k : ℕ) (hk : 2 * k ≤ Module.finrank (ZMod 2) V) :
    ∃ seeds : Fin k → V,
      let L := span (ZMod 2) (Set.range (orbitPairCoordinates a seeds))
      Module.finrank (ZMod 2) L = 2 * k ∧ L.map a.toLinearMap = L := by
  induction k with
  | zero =>
    let seeds : Fin 0 → V := Fin.elim0
    have hr : Set.range (orbitPairCoordinates a seeds) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨i, _⟩, _⟩
      exact i.elim0
    exact ⟨seeds, by simp [hr]⟩
  | succ k ih =>
    obtain ⟨seeds, hL, hLmap⟩ := ih (by omega)
    let L := span (ZMod 2) (Set.range (orbitPairCoordinates a seeds))
    change Module.finrank (ZMod 2) L = 2 * k at hL
    change L.map a.toLinearMap = L at hLmap
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ L := by
      by_contra! hall
      have htop : L = ⊤ := eq_top_iff.mpr fun x _ => hall x
      rw [htop, finrank_top] at hL
      omega
    have hx₀ : x ≠ 0 := fun h => hx (h ▸ L.zero_mem)
    let A := (orbitPlaneMap a x).range
    have hA : Module.finrank (ZMod 2) A = 2 := (orbitPlane a ha hfix ⟨x, hx₀⟩).val.property
    have hAmap : A.map a.toLinearMap = A := orbitPlane_map_eq a ha hfix x
    have hxA : x ∈ A := ⟨(1, 0), by simp [orbitPlaneMap]⟩
    have hdisj : Disjoint A L := by
      apply Submodule.disjoint_def.mpr
      intro z hzA hzL
      by_contra hz
      let C := (orbitPlaneMap a z).range
      have hC : Module.finrank (ZMod 2) C = 2 := (orbitPlane a ha hfix ⟨z, hz⟩).val.property
      have hCA : C = A := Submodule.eq_of_le_of_finrank_le
        (orbitPlane_le_invariant a hAmap hzA) (by omega)
      have hCL : C ≤ L := orbitPlane_le_invariant a hLmap hzL
      exact hx (hCL (hCA ▸ hxA))
    refine ⟨Fin.cons x seeds, ?_⟩
    dsimp only
    rw [orbitPairCoordinates_cons]
    change Module.finrank (ZMod 2) (A ⊔ L : Submodule (ZMod 2) V) = 2 * (k + 1) ∧
      (A ⊔ L).map a.toLinearMap = A ⊔ L
    constructor
    · have hd := Submodule.finrank_sup_add_finrank_inf_eq A L
      rw [hdisj.eq_bot, finrank_bot, add_zero, hA, hL] at hd
      omega
    · rw [Submodule.map_sup, hAmap, hLmap]

/-- A binary space of dimension twice the seed count is spanned by the
seeds and their images under the fixed-point-free rotation. -/
theorem exists_binary_ternary_orbit_seeds_span_of_finrank (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hfix : ∀ x : V, a x = x → x = 0) {k : ℕ}
    (hd : Module.finrank (ZMod 2) V = 2 * k) :
    ∃ seeds : Fin k → V,
      Submodule.span (ZMod 2) (Set.range fun p : Fin k × ℕ => (a ^ p.2) (seeds p.1)) = ⊤ := by
  obtain ⟨seeds, hspan, _⟩ := exists_ternary_orbit_pair_coordinates a ha hfix k hd.ge
  have htop : span (ZMod 2) (Set.range (orbitPairCoordinates a seeds)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan.trans hd.symm)
  refine ⟨seeds, eq_top_iff.mpr ?_⟩
  rw [← htop]
  apply span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  by_cases hj : j = 0
  · exact subset_span ⟨(i, 0), by simp [orbitPairCoordinates, hj]⟩
  · exact subset_span ⟨(i, 1), by simp [orbitPairCoordinates, hj]⟩

/-- Choose a basis whose consecutive pairs are a seed and its rotated image. -/
theorem exists_binary_ternary_orbit_basis (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hfix : ∀ x : V, a x = x → x = 0) {k : ℕ}
    (hd : Module.finrank (ZMod 2) V = 2 * k) :
    ∃ b : Module.Basis (Fin k × Fin 2) (ZMod 2) V, ∀ i, b (i, 1) = a (b (i, 0)) := by
  obtain ⟨seeds, hspan, _⟩ := exists_ternary_orbit_pair_coordinates a ha hfix k hd.ge
  have htop : span (ZMod 2) (Set.range (orbitPairCoordinates a seeds)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan.trans hd.symm)
  have hc : Fintype.card (Fin k × Fin 2) = Module.finrank (ZMod 2) V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd, Nat.mul_comm]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ htop.ge hc, ?_⟩
  simp [orbitPairCoordinates]

/-- Lift one seed per moving plane and one generator per fixed dimension. -/
theorem exists_binary_ternary_frattini_generators_of_moving_finrank {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3)
    (e : G ⧸ frattini G ≃* Multiplicative V)
    {k : ℕ}
    (hm : Module.finrank (ZMod 2) (ternaryMoving
      (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a)))) = 2 * k) :
    let α := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a))
    ∃ (f : Fin (Module.finrank (ZMod 2) (ternaryFixed α)) → G) (u : Fin k → G),
      (∀ i, a (f i) = f i) ∧ Subgroup.closure (Set.range f ∪ Set.range
        (fun i : Fin 3 × Fin k => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β := frattiniQuotientMulAut G a
  let α := binaryMulAutLinearEquiv V (MulAut.congr e β)
  have hβ3 : β ^ 3 = 1 := by
    change frattiniQuotientMulAut G a ^ 3 = 1
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hα3 : α ^ 3 = 1 := by
    dsimp only [α]
    rw [← map_pow, ← map_pow, hβ3, map_one, map_one]
  let F := ternaryFixed α
  let M := ternaryMoving α
  let ρ := ternaryMovingRotation α hα3
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) F
  obtain ⟨s, hs⟩ := exists_binary_ternary_orbit_seeds_span_of_finrank ρ
    (ternaryMovingRotation_cube α hα3) (ternaryMovingRotation_free α hα3) hm
  let v (i : Fin (Module.finrank (ZMod 2) F)) : V := b i
  let w (i : Fin k) : V := s i
  have hv (i : Fin (Module.finrank (ZMod 2) F)) : α (v i) = v i :=
    (mem_ternaryFixed_iff α (v i)).mp (b i).property
  have hvSpan : Submodule.span (ZMod 2) (Set.range v) = F := by
    have hvRange : Set.range v = F.subtype '' Set.range b := by
      change Set.range (F.subtype ∘ b) = F.subtype '' Set.range b
      rw [Set.range_comp]
    rw [hvRange, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hp (n : ℕ) (x : M) : ((ρ ^ n) x : V) = (α ^ n) (x : V) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' ρ, pow_succ' α, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
      exact (coe_ternaryMovingRotation_apply α hα3 ((ρ ^ n) x)).trans (congrArg α (ih x))
  have hwSpan : Submodule.span (ZMod 2) (Set.range
      (fun i : Fin k × ℕ => (α ^ i.2) (w i.1))) = M := by
    have hwRange : Set.range (fun i : Fin k × ℕ => (α ^ i.2) (w i.1)) = M.subtype ''
        Set.range (fun i : Fin k × ℕ => (ρ ^ i.2) (s i.1)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => (hp i.2 (s i.1)).symm)
    rw [hwRange, Submodule.span_image, hs, Submodule.map_top, Submodule.range_subtype]
  have hspan : Submodule.span (ZMod 2) (Set.range v ∪ Set.range
      (fun i : Fin k × ℕ => (α ^ i.2) (w i.1))) = ⊤ := by
    rw [Submodule.span_union, hvSpan, hwSpan]
    exact (ternaryFixed_isCompl_moving α hα3).sup_eq_top
  have hcoord (x : G ⧸ frattini G) : e (β x) = Multiplicative.ofAdd (α (e x).toAdd) := by
    change e (β x) = e (β (e.symm (e x)))
    rw [e.symm_apply_apply]
  obtain ⟨f, u, _, hf, _, hgen⟩ := exists_frattini_linear_orbit_generating_lifts
    hG a ha e α hcoord v w hv hspan
  exact ⟨f, u, hf, hgen⟩

end Erdos1160

/-- info: 'Erdos1160.exists_binary_ternary_orbit_seeds_span_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_orbit_seeds_span_of_finrank

/-- info: 'Erdos1160.exists_binary_ternary_orbit_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_orbit_basis

/-- info: 'Erdos1160.exists_binary_ternary_frattini_generators_of_moving_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_frattini_generators_of_moving_finrank
