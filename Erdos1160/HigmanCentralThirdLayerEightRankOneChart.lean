module

public import Erdos1160.HigmanCentralThirdLayerEightProfiles
public import Erdos1160.HigmanCentralThirdLayerEightSupportedBasis
public import Erdos1160.HigmanSupportedRankOneThreeScalarCount
public import Erdos1160.HigmanThirdLayerRankOneThreeScalarCount

import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil
import Erdos1160.HigmanCentralThirdLayerDiagonalChart
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem exists_binary_first_functional_coordinates {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    [FiniteDimensional 𝔽₂ V] {d : ℕ} (hd : Module.finrank 𝔽₂ V = d)
    (a : V →ₗ[𝔽₂] 𝔽₂) (ha : a ≠ 0) :
    ∃ (hd₁ : 1 ≤ d) (v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)), ∀ x, a x = v x ⟨0, hd₁⟩ := by
  let A : V →ₗ[𝔽₂] (Fin 1 → 𝔽₂) := LinearMap.pi (fun _ => a)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨v, hv⟩ := exists_binary_evaluation_one a ha
    refine ⟨f 0 • v, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change a (f 0 • v) = f i
    simp [hv, hi]
  obtain ⟨hd₁, v, hv⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  exact ⟨hd₁, v, fun x => hv x 0⟩

private theorem exists_binary_two_functional_coordinates {W : Type*} [AddCommGroup W] [Module 𝔽₂ W]
    [FiniteDimensional 𝔽₂ W] {k : ℕ} (hk : Module.finrank 𝔽₂ W = k)
    (b₀ b₁ : W →ₗ[𝔽₂] 𝔽₂) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hneq : b₀ ≠ b₁) :
    ∃ (hk₂ : 2 ≤ k) (w : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)),
      (∀ x, b₀ x = w x (Fin.castLE hk₂ 0)) ∧ ∀ x, b₁ x = w x (Fin.castLE hk₂ 1) := by
  let B : W →ₗ[𝔽₂] (Fin 2 → 𝔽₂) := LinearMap.pi (fun s => if s = 0 then b₀ else b₁)
  have hB : Function.Surjective B := by
    intro f
    obtain ⟨x, hx₀, hx₁⟩ := exists_binary_evaluation_one_zero b₀ b₁ hb₀ hneq
    obtain ⟨y, hy₁, hy₀⟩ := exists_binary_evaluation_one_zero b₁ b₀ hb₁ hneq.symm
    refine ⟨f 0 • x + f 1 • y, ?_⟩
    funext i
    fin_cases i
    · change b₀ (f 0 • x + f 1 • y) = f 0
      simp [hx₀, hy₀]
    · change b₁ (f 0 • x + f 1 • y) = f 1
      simp [hx₁, hy₁]
  obtain ⟨hk₂, w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk B hB
  exact ⟨hk₂, w, fun x => hw x 0, fun x => hw x 1⟩

private theorem rankOneJacobi_coefficient_zero {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    [AddCommGroup W] [Module 𝔽₂ W] {d k : ℕ}
    (v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)) (w : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂))
    (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] EightCoordinateSpace) (a : V →ₗ[𝔽₂] 𝔽₂)
    (b : W →ₗ[𝔽₂] 𝔽₂) (ℓ : EightCoordinateSpace →ₗ[𝔽₂] 𝔽₂)
    (i₀ : Fin d) (hi₀ : i₀.val = 0) (j₀ : Fin k)
    (hrow : ∀ x, a x = v x i₀) (hcol : ∀ x, b x = w x j₀)
    (hscalar : ∀ x y, ℓ (c x y) = a y * b x) (D : Idx d → Fin k → 𝔽₂)
    (hJac : ∀ q : JacobiTriple d,
      c (w.symm (D ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩)) (v.symm (Pi.single q.val.1 1)) +
      c (w.symm (D ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩)) (v.symm (Pi.single q.val.2.1 1)) +
      c (w.symm (D ⟨(q.val.1, q.val.2.1), q.property.1.le⟩)) (v.symm (Pi.single q.val.2.2 1)) = 0)
    (p : RankOneHPair d) : D p.val j₀ = 0 := by
  let j := p.val.val.1
  let m := p.val.val.2
  have hij : i₀ < j := by
    change i₀.val < j.val
    rw [hi₀]
    exact p.property.2
  have hjm : j < m := p.property.1
  have him := hij.trans hjm
  have ha₀ : a (v.symm (Pi.single i₀ 1)) = 1 := by
    rw [hrow, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  have ha_j : a (v.symm (Pi.single j 1)) = 0 := by
    rw [hrow, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hij.ne]
  have ha_m : a (v.symm (Pi.single m 1)) = 0 := by
    rw [hrow, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne him.ne]
  have h := hJac ⟨(i₀, j, m), hij, hjm⟩
  change c (w.symm (D ⟨(j, m), hjm.le⟩)) (v.symm (Pi.single i₀ 1)) +
    c (w.symm (D ⟨(i₀, m), him.le⟩)) (v.symm (Pi.single j 1)) +
    c (w.symm (D ⟨(i₀, j), hij.le⟩)) (v.symm (Pi.single m 1)) = 0 at h
  simpa only [map_add, map_zero, hscalar, ha₀, ha_j, ha_m, one_mul, zero_mul, add_zero,
    hcol, LinearEquiv.apply_symm_apply] using congrArg (fun z : EightCoordinateSpace => ℓ z) h

/-- Two lower functionals and a common upper rank-one functional give a
normalized order-eight chart. The strict hyperplane coefficients vanish in
both lower coordinates, and each scalar action has rank at most one. -/
theorem exists_rankOneThreeScalarChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank 𝔽₂ (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank 𝔽₂ (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c)
    (hr : ∀ ℓ : EightCoordinateSpace →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ ℓ).flip.range ≤ 1) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (a : V →ₗ[𝔽₂] 𝔽₂) (b₀ b₁ : W →ₗ[𝔽₂] 𝔽₂),
      a ≠ 0 → b₀ ≠ 0 → b₁ ≠ 0 → b₀ ≠ b₁ →
      (∃ ℓ : EightCoordinateSpace →ₗ[𝔽₂] 𝔽₂, ∀ w v, ℓ (c w v) = a v * b₀ w) →
      ((∃ ℓ : EightCoordinateSpace →ₗ[𝔽₂] 𝔽₂, ∀ w v, ℓ (c w v) = a v * b₁ w) ∨
        ∀ x y : G, b₁ (qW ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0) →
      ∃ hk' : 2 ≤ k, HasRankOneThreeScalarChart d hk' G := by
  dsimp only
  intro a b₀ b₁ ha hb₀ hb₁ hdistinct hfirst hsecond
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  let : FiniteDimensional 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨hd₁, v, hv⟩ := exists_binary_first_functional_coordinates hd a ha
  obtain ⟨hk₂, w, hw₀, hw₁⟩ := exists_binary_two_functional_coordinates hk b₀ b₁ hb₀ hb₁ hdistinct
  obtain ⟨C, hAct, hLifts, hJac, hChart⟩ :=
    exists_centralThirdLayerChart_with_coefficient_lifts_of_coordinates v w hcent e c hc
  let i₀ : Fin d := ⟨0, hd₁⟩
  refine ⟨hk₂, C, ⟨?_, ?_⟩, hChart⟩
  · intro p s
    fin_cases s
    · obtain ⟨ℓ, hℓ⟩ := hfirst
      exact rankOneJacobi_coefficient_zero v w c a b₀ ℓ i₀ rfl (Fin.castLE hk₂ 0) hv hw₀ hℓ
        (fun q => (C.coeff q).1) hJac p
    · rcases hsecond with ⟨ℓ, hℓ⟩ | hstrict
      · exact rankOneJacobi_coefficient_zero v w c a b₁ ℓ i₀ rfl (Fin.castLE hk₂ 1) hv hw₁ hℓ
          (fun q => (C.coeff q).1) hJac p
      · obtain ⟨x, y, hlift⟩ := hLifts p.val p.property.1
        have h := hstrict x y
        rw [hw₁, ← hlift] at h
        exact h
  · intro s
    let f := (c.compr₂ (LinearMap.proj s)).flip
    have heq : (fun i j => C.action i j s) = fun i j => f (v.symm (Pi.single i 1)) (w.symm (Pi.single j 1)) :=
      funext fun i => funext fun j => congrFun (hAct i j) s
    rw [heq]
    exact hasBinaryArrayRankAtMost_of_pairing 1 f (hr (LinearMap.proj s))
      (fun i => v.symm (Pi.single i 1)) (fun j => w.symm (Pi.single j 1))


/-- The common upper functional and compatible lower basis confine all actions
to the first upper coordinate and the first three lower coordinates. -/
theorem exists_supportedRankOneThreeScalarChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank 𝔽₂ (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank 𝔽₂ (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (e : EightCentralCoordinates G) (c : EightLayerPairing G) (hc : RepresentsEightLayerPairing e c) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (a : V →ₗ[𝔽₂] 𝔽₂) (B : W →ₗ[𝔽₂] EightCoordinateSpace) (b₀ b₁ : W →ₗ[𝔽₂] 𝔽₂),
      a ≠ 0 → b₀ ≠ 0 → b₁ ≠ 0 → b₀ ≠ b₁ →
      (∀ w v, c w v = a v • B w) →
      ((∃ i j : Fin 3, b₀ = (LinearMap.proj i).comp B ∧ b₁ = (LinearMap.proj j).comp B) ∨
        ∃ z, ∀ w, B w = b₀ w • z) →
      (∃ ℓ : EightCoordinateSpace →ₗ[𝔽₂] 𝔽₂, ∀ w v, ℓ (c w v) = a v * b₀ w) →
      ((∃ ℓ : EightCoordinateSpace →ₗ[𝔽₂] 𝔽₂, ∀ w v, ℓ (c w v) = a v * b₁ w) ∨
        ∀ x y : G, b₁ (qW ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0) →
      ∃ hk' : 2 ≤ k, HasSupportedRankOneThreeScalarChart d hk' G := by
  dsimp only
  intro a B b₀ b₁ ha hb₀ hb₁ hdistinct hfac hB hfirst hsecond
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  let : FiniteDimensional 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨hd₁, v, hv⟩ := exists_binary_first_functional_coordinates hd a ha
  obtain ⟨hk₂, w, hw₀, hw₁, htail⟩ :=
    exists_binary_two_functional_coordinates_with_support hk B b₀ b₁ hb₀ hb₁ hdistinct hB
  obtain ⟨C, hAct, hLifts, hJac, hChart⟩ :=
    exists_centralThirdLayerChart_with_coefficient_lifts_of_coordinates v w hcent e c hc
  let i₀ : Fin d := ⟨0, hd₁⟩
  refine ⟨hk₂, C, ⟨?_, ?_⟩, hChart⟩
  · intro p s
    fin_cases s
    · obtain ⟨ℓ, hℓ⟩ := hfirst
      exact rankOneJacobi_coefficient_zero v w c a b₀ ℓ i₀ rfl (Fin.castLE hk₂ 0) hv hw₀ hℓ
        (fun q => (C.coeff q).1) hJac p
    · rcases hsecond with ⟨ℓ, hℓ⟩ | hstrict
      · exact rankOneJacobi_coefficient_zero v w c a b₁ ℓ i₀ rfl (Fin.castLE hk₂ 1) hv hw₁ hℓ
          (fun q => (C.coeff q).1) hJac p
      · obtain ⟨x, y, hlift⟩ := hLifts p.val p.property.1
        have h := hstrict x y
        rw [hw₁, ← hlift] at h
        exact h
  · intro i j s hs
    rw [hAct i j, hfac]
    rcases hs with hi | hj
    · have hne : i₀ ≠ i := by
        intro he
        have he' : (0 : ℕ) = i.val := congrArg Fin.val he
        omega
      have hz : a (v.symm (Pi.single i 1)) = 0 := by
        rw [hv, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hne]
      simp only [hz, zero_smul, Pi.zero_apply]
    · simp only [htail j hj, smul_zero, Pi.zero_apply]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_rankOneThreeScalarChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_rankOneThreeScalarChart_of_pairing

/-- info: 'Erdos1160.Higman.exists_supportedRankOneThreeScalarChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_supportedRankOneThreeScalarChart_of_pairing
