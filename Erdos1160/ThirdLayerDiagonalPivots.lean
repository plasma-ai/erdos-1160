module

public import Erdos1160.ThirdLayerDiagonalChart
public import Erdos1160.BinarySpanningPivots
public import Erdos1160.HigmanJacobiDiagonal

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A diagonalized third-layer commutator pairing yields relator data
whose quotient coefficients satisfy the Jacobi equations. -/
theorem exists_diagonalJacobiChart_of_coordinates_with_pivots {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup 2 G) {d k r : ℕ} (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a)) →
      ∃ (piv : Fin (k - r) ↪ Idx d) (C : ThirdLayerRelatorData d k),
        DiagonalJacobiRelators hk C ∧ Nonempty (ThirdLayerChart C G) ∧
        ∀ i (j : Fin (k - r)),
          (C.coeff (piv i)).1 (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd r j)) =
            (Pi.single i (1 : ZMod 2) : Fin (k - r) → ZMod 2) j := by
  dsimp only
  intro e c hc hd₀
  let R := exponentTwoLayer (⊤ : Subgroup G)
  obtain ⟨x₀, _, _, hx₀, _, _, _, _, _⟩ := exists_thirdLayer_normalized_coordinates v w e
  let b (p : Idx d) := w (thirdLayerUpperCoefficient x₀ p)
  have hb : Submodule.span (ZMod 2) (Set.range b) = ⊤ := by
    change Submodule.span (ZMod 2) (Set.range (w.toLinearMap ∘ thirdLayerUpperCoefficient x₀)) = ⊤
    rw [Set.range_comp w.toLinearMap (thirdLayerUpperCoefficient x₀), ← Submodule.map_span,
      thirdLayerUpperCoefficient_span_eq_top_of_basis_lifts hG v x₀ hx₀,
      Submodule.map_top, LinearMap.range_eq_top.2 w.surjective]
  obtain ⟨piv, A, hA, hpiv⟩ := exists_binary_spanning_tail_pivots hk b hb
  let w₀ := w
  let w := w₀.trans A
  have hd i a : c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a) := by
    rw [hd₀]
    unfold diagonalCommutatorPairing
    split
    · rename_i hi
      change w₀ a ⟨i.val, hi.trans_le hk⟩ = A (w₀ a) ⟨i.val, hi.trans_le hk⟩
      exact (hA (w₀ a) ⟨i.val, hi⟩).symm
    · rfl
  obtain ⟨C, hC, X, hx, hc₁⟩ :=
    exists_diagonalJacobiChart_of_coordinates_with_upper_coefficients hk v w e c hc hd
  have hsame : thirdLayerUpperCoefficient X.x = thirdLayerUpperCoefficient x₀ := by
    apply thirdLayerUpperCoefficient_eq_of_lifts
    intro i
    have hq := Additive.ofMul.injective (v.injective ((hx i).trans (hx₀ i).symm))
    have hmap : (R.subgroupOf (⊤ : Subgroup G)).map
        (Subgroup.topEquiv (G := G)).toMonoidHom = R := map_subgroupOf_eq_of_le le_top
    exact congrArg (QuotientGroup.congr _ _ (Subgroup.topEquiv (G := G)) hmap) hq
  refine ⟨piv, C, hC, ⟨X⟩, fun i j => ?_⟩
  rw [hc₁, hsame]
  exact hpiv i j

/-- The pivot normalization applies at the intrinsic rank of the commutator pairing. -/
theorem exists_diagonalJacobiPivotChart_of_pairing {G : Type*} [Group G] [Finite G] {d k : ℕ}
    (hG : IsPGroup 2 G)
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      let r := Module.finrank (ZMod 2) c.flip.range
      r ≤ d ∧ ∃ (hrk : r ≤ k) (piv : Fin (k - r) ↪ Idx d) (C : ThirdLayerRelatorData d k),
        DiagonalJacobiRelators hrk C ∧ Nonempty (ThirdLayerChart C G) ∧
        ∀ i (j : Fin (k - r)),
          (C.coeff (piv i)).1 (Fin.cast (Nat.add_sub_of_le hrk) (Fin.natAdd r j)) =
            (Pi.single i (1 : ZMod 2) : Fin (k - r) → ZMod 2) j := by
  dsimp only
  intro e c hc
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, bV, eW, h⟩ := exists_diagonalCommutatorPairing_bases c.flip hd hk
  rw [← hrank]
  refine ⟨hrd, hrk, exists_diagonalJacobiChart_of_coordinates_with_pivots hG hrk bV.equivFun eW e c hc ?_⟩
  intro i y
  have hb : bV.equivFun.symm (Pi.single i 1) = bV i := by
    apply bV.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
  rw [hb]
  exact h i y

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_diagonalJacobiChart_of_coordinates_with_pivots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_diagonalJacobiChart_of_coordinates_with_pivots

/-- info: 'Erdos1160.Higman.exists_diagonalJacobiPivotChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_diagonalJacobiPivotChart_of_pairing
