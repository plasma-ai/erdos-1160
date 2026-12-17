module

public import Erdos1160.HigmanCentralElementaryThirdLayerCappedChart
public import Erdos1160.HigmanCentralElementaryThirdLayerJointChart
public import Erdos1160.BinaryArraySupport

import Erdos1160.BinarySurjectionRangeCoordinates
import all Erdos1160.HigmanCentralElementaryThirdLayerCappedChart
import all Erdos1160.HigmanCentralThirdLayerSixteenSupportedIntrinsic
import all Erdos1160.TwoGroupSmallThirdLayer

/-!
# Normalized joint charts for an order-32 third layer of maximum scalar rank three
-/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem exists_binarySixRowCoordinates_preserving_first_three
    {V : Type*} [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V] {d : ℕ}
    (hd : 3 ≤ d) (v₀ : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)) (f : Fin 3 → (V →ₗ[𝔽₂] 𝔽₂)) :
    ∃ v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂),
      (∀ x (j : Fin 3), v x (Fin.castLE hd j) = v₀ x (Fin.castLE hd j)) ∧
      ∀ (j : Fin 3) (i : Fin d), min 6 d ≤ i.val → f j (v.symm (Pi.single i 1)) = 0 := by
  let U := (Fin 2 × Fin 3) → 𝔽₂
  let head (j : Fin 3) : V →ₗ[𝔽₂] 𝔽₂ :=
    (LinearMap.proj (Fin.castLE hd j)).comp v₀.toLinearMap
  let A : Fin 2 → Fin 3 → (V →ₗ[𝔽₂] 𝔽₂) := Fin.cases head (fun _ => f)
  let F : V →ₗ[𝔽₂] U := LinearMap.pi fun t => A t.1 t.2
  let p : U →ₗ[𝔽₂] (Fin 3 → 𝔽₂) := LinearMap.pi fun j => LinearMap.proj (0, j)
  have hhead (x : V) (j : Fin 3) : p (F x) j = v₀ x (Fin.castLE hd j) := rfl
  have hp : Function.Surjective (p.comp F) := by
    intro y
    let z (i : Fin d) : 𝔽₂ := if hi : i.val < 3 then y ⟨i.val, hi⟩ else 0
    refine ⟨v₀.symm z, ?_⟩
    funext j
    change p (F (v₀.symm z)) j = y j
    rw [hhead, LinearEquiv.apply_symm_apply]
    change (if hj : j.val < 3 then y ⟨j.val, hj⟩ else 0) = y j
    rw [dite_eq_left j.isLt]
  have hdim : Module.finrank 𝔽₂ V = d := v₀.finrank_eq.trans (Module.finrank_fin_fun (R := 𝔽₂))
  obtain ⟨s, _, hsd, v, hs, hv, htail⟩ :=
    exists_binary_coordinates_preserving_composed_surjection hdim F p hp
  have h₆ : s ≤ 6 := by
    rw [hs]
    apply (Submodule.finrank_le F.range).trans_eq
    change Module.finrank 𝔽₂ ((Fin 2 × Fin 3) → 𝔽₂) = 6
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨v, ?_, ?_⟩
  · intro x j
    exact (hv x j).symm.trans (hhead x j)
  · intro j i hi
    have h := congrFun (htail i ((le_min h₆ hsd).trans hi)) (1, j)
    change f j (v.symm (Pi.single i 1)) = 0 at h
    exact h

/-- All four actions use the first three columns, and the first action has
its rows in the first six upper coordinates. -/
def HasThirtyTwoRankThreeSupportedActions {d k : ℕ} (A : Fin 4 → Fin d → Fin k → 𝔽₂) : Prop :=
  HasBinaryArraySupport (min 6 d) 3 (A 0) ∧
    ∀ l : Fin 3, HasBinaryArraySupport d 3 (A l.succ)

/-- The four actions have rank at most three, and one has an exterior entry. -/
def HasThirtyTwoRankThreeExteriorActions {d k : ℕ} (A : Fin 4 → Fin d → Fin k → 𝔽₂) : Prop :=
  (∀ l, HasBinaryArrayRankAtMost 3 (A l)) ∧
    ∃ (l : Fin 4) (i : Fin d) (j : Fin k), 3 ≤ j.val ∧ A l i j = 1

set_option maxHeartbeats 1000000 in
/-- An order-32 group of maximum scalar rank three admits a joint chart in
one of the supported and exterior action families. -/
theorem thirtyTwoMaximumScalarRankThree_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralElementaryThirdLayerMaximumScalarRank 4 3 G) :
    ∃ d k : ℕ, d + k + 5 = n ∧ 3 ≤ d ∧ ∃ hk : 3 ≤ k,
      HasJointScalarChart d hk HasThirtyTwoRankThreeSupportedActions G ∨
        HasJointScalarChart d hk HasThirtyTwoRankThreeExteriorActions G := by
  obtain ⟨hcent, e, c, hc, hrank, hcap⟩ := maximumScalar_first_coordinate h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let d := Group.rank G
  let k := n - d - 5
  have hK : Nat.card K = 2 ^ 5 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 5 → 𝔽₂) = 2 ^ 5
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdn : d + 5 ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : (5 + k) + d = n := by dsimp only [k]; omega
  have hG' : Nat.card G = 2 ^ ((5 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite 𝔽₂ V := Module.Finite.of_finite
  let : Module.Finite 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨s, hrd, hrk, hs, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hs' : s = 3 := hs.trans hrank
  clear hs
  subst s
  let v₀ := bV.equivFun
  have hDiag₀ (i : Fin d) (y : W) :
      c y (v₀.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (w y) := by
    have hi : v₀.symm (Pi.single i 1) = bV i := by
      apply v₀.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, v₀, Module.Basis.equivFun_self, eq_comm]
    rw [hi]
    exact hb i y
  let f (j : Fin 3) : V →ₗ[𝔽₂] 𝔽₂ :=
    (LinearMap.proj (0 : Fin 4).succ).comp (c (w.symm (Pi.single (Fin.castLE hrk j) 1)))
  obtain ⟨v, hhead, htail⟩ := exists_binarySixRowCoordinates_preserving_first_three hrd v₀ f
  have hDiag (i : Fin d) (y : W) :
      c y (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hrk i (w y) := by
    let L : V →ₗ[𝔽₂] 𝔽₂ := (LinearMap.proj (0 : Fin 5)).comp (c y)
    have hL (j : Fin d) (hj : 3 ≤ j.val) : L (v₀.symm (Pi.single j 1)) = 0 := by
      change c y (v₀.symm (Pi.single j 1)) 0 = 0
      rw [hDiag₀, diagonalCommutatorPairing, dite_eq_right (Nat.not_lt.mpr hj), LinearMap.zero_apply]
    have he := scalar_eq_zero_of_supported_basis hrd v₀ L hL
      (v.symm (Pi.single i 1) - v₀.symm (Pi.single i 1)) (fun j => by
        rw [map_sub, Pi.sub_apply, ← hhead (v.symm (Pi.single i 1)) j,
          v.apply_symm_apply, v₀.apply_symm_apply, sub_self])
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).trans (hDiag₀ i y)
  let P := c.flip.compl₁₂ v.symm.toLinearMap w.symm.toLinearMap
  have hP (i : Fin d) (y : Fin k → 𝔽₂) :
      P (Pi.single i 1) y 0 = diagonalCommutatorPairing hrk i y := by
    simpa only [P, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using hDiag i (w.symm y)
  obtain ⟨C, hA, hJac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  have hAct (i : Fin d) (j : Fin k) : C.action i j = P (Pi.single i 1) (Pi.single j 1) := hA i j
  have hAct₀ (i : Fin d) (j : Fin k) :
      C.action i j 0 = diagonalCommutatorPairing hrk i (Pi.single j 1) :=
    (congrFun (hAct i j) 0).trans (hP i _)
  have hL (s : Fin 5) (i : Fin d) :
      scalarArrayPairing (fun a b => C.action a b s) i =
        (LinearMap.proj s).comp (P (Pi.single i 1)) := by
    apply (Pi.basisFun 𝔽₂ (Fin k)).ext
    intro j
    rw [Pi.basisFun_apply, scalarArrayPairing_apply_single]
    exact congrFun (hAct i j) s
  have hOther (s : Fin 5) :
      jacobiCoefficientMap (scalarArrayPairing (fun a b => C.action a b s)) (fun p => (C.coeff p).1) = 0 := by
    have hf (i : Fin d) (x : Fin k → 𝔽₂) :
        scalarArrayPairing (fun a b => C.action a b s) i x = P (Pi.single i 1) x s :=
      LinearMap.congr_fun (hL s i) x
    funext q
    change scalarArrayPairing (fun a b => C.action a b s) q.val.1
        (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) q.val.2.2
        (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [hf, P, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      Pi.add_apply, Pi.zero_apply] using congrFun (hJac q) s
  have hfirst :
      scalarArrayPairing (fun a b => C.action a b 0) = diagonalCommutatorPairing hrk := by
    funext i
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun (hL 0 i) x).trans (hP i x)
  have hDiagJac : jacobiCoefficientMap (diagonalCommutatorPairing hrk) (fun p => (C.coeff p).1) = 0 := by
    rw [← hfirst]
    exact hOther 0
  let A (l : Fin 4) (i : Fin d) (j : Fin k) := C.action i j l.succ
  refine ⟨d, k, by omega, hrd, hrk, ?_⟩
  by_cases hExt : ∃ (l : Fin 4) (i : Fin d) (j : Fin k), 3 ≤ j.val ∧ A l i j = 1
  · have hLow (l : Fin 4) : HasBinaryArrayRankAtMost 3 (A l) := by
      have he : A l =
          fun i j => (c.compr₂ (LinearMap.proj l.succ)).flip
            (v.symm (Pi.single i 1)) (w.symm (Pi.single j 1)) :=
        funext fun i => funext fun j => congrFun (hA i j) l.succ
      rw [he]
      exact hasBinaryArrayRankAtMost_of_pairing 3 _ (hcap (LinearMap.proj l.succ)) _ _
    exact Or.inr ⟨C, ⟨⟨hAct₀, hDiagJac⟩, ⟨hLow, hExt⟩, fun l => hOther l.succ⟩, hChart⟩
  · have hcol (l : Fin 4) (i : Fin d) (j : Fin k) (hj : 3 ≤ j.val) : A l i j = 0 := by
      have h01 : ∀ z : 𝔽₂, z = 0 ∨ z = 1 := by decide
      exact (h01 _).resolve_right (fun h₁ => hExt ⟨l, i, j, hj, h₁⟩)
    have hSupp : HasThirtyTwoRankThreeSupportedActions A := by
      constructor
      · intro i j hij
        by_cases hj : 3 ≤ j.val
        · exact hcol 0 i j hj
        · let j' : Fin 3 := ⟨j.val, Nat.lt_of_not_ge hj⟩
          have hj' : Fin.castLE hrk j' = j := Fin.ext rfl
          have hz := htail j' i (hij.resolve_right hj)
          change c (w.symm (Pi.single (Fin.castLE hrk j') 1)) (v.symm (Pi.single i 1)) (0 : Fin 4).succ = 0 at hz
          rw [hj'] at hz
          exact (congrFun (hA i j) (0 : Fin 4).succ).trans hz
      · intro l i j hij
        exact hcol l.succ i j (hij.resolve_left (Nat.not_le_of_gt i.isLt))
    exact Or.inl ⟨C, ⟨⟨hAct₀, hDiagJac⟩, hSupp, fun l => hOther l.succ⟩, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirtyTwoMaximumScalarRankThree_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirtyTwoMaximumScalarRankThree_chart_cover
