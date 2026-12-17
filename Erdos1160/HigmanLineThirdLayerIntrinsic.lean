module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanLineThirdLayer
public import Erdos1160.BinarySurjectionCoordinates

import Erdos1160.HigmanBinaryRankOnePencil
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A line-valued action and an independent functional vanishing on the
projected commutators give the two coordinate constraints of a line chart. -/
theorem exists_lineFourChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin 2 → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin 2 → ZMod 2))
      (a : V →ₗ[ZMod 2] ZMod 2) (b τ : W →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ w v, c w v = a v • (Pi.single 0 (b w) : Fin 2 → ZMod 2)) →
      a ≠ 0 → b ≠ 0 → τ ≠ 0 → τ ≠ b →
      (∀ x y : G, τ (qW ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0) →
      ∃ hk' : 2 ≤ k, HasLineFourChart d hk' G := by
  dsimp only
  intro e c a b τ hc hfac ha hb hτ hτb hstrict
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  let A : V →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => a)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨v, hv⟩ := exists_binary_evaluation_one a ha
    refine ⟨f 0 • v, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change a (f 0 • v) = f i
    simp [hv, hi]
  obtain ⟨hd₁, v, hv⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  let B : W →ₗ[ZMod 2] (Fin 2 → ZMod 2) := LinearMap.pi (fun s => if s = 0 then b else τ)
  have hB : Function.Surjective B := by
    intro f
    obtain ⟨x, hbx, hτx⟩ := exists_binary_evaluation_one_zero b τ hb hτb.symm
    obtain ⟨y, hτy, hby⟩ := exists_binary_evaluation_one_zero τ b hτ hτb
    refine ⟨f 0 • x + f 1 • y, ?_⟩
    funext i
    fin_cases i
    · change b (f 0 • x + f 1 • y) = f 0
      simp [hbx, hby]
    · change τ (f 0 • x + f 1 • y) = f 1
      simp [hτx, hτy]
  obtain ⟨hk₂, w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk B hB
  have hbW (u : W) : b u = w u ⟨0, by omega⟩ := hw u 0
  have hτW (u : W) : τ u = w u ⟨1, by omega⟩ := hw u 1
  have hrow (u : W) (i : Fin d) :
      c u (v.symm (Pi.single i 1)) = if i.val = 0 then (Pi.single 0 (b u) : Fin 2 → ZMod 2) else 0 := by
    have hcoord : a (v.symm (Pi.single i 1)) = (Pi.single i 1 : Fin d → ZMod 2) (Fin.castLE hd₁ 0) := by
      exact (hv _ 0).trans (congrFun (v.apply_symm_apply _) _)
    rw [hfac, hcoord]
    by_cases hi : i.val = 0 <;> simp [Pi.single_apply, Fin.ext_iff, eq_comm, hi]
  obtain ⟨C, hAct, hLifts, hJac, hChart⟩ :=
    exists_centralThirdLayerChart_with_coefficient_lifts_of_coordinates v w hcent e c hc
  refine ⟨hk₂, C, ⟨?_, ?_, ?_⟩, hChart⟩
  · intro i j s
    rw [hAct, hrow]
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, hbW, LinearEquiv.apply_symm_apply]
      by_cases hs : s = 0
      · subst s
        rw [Pi.single_eq_same]
        by_cases hj : j.val = 0
        · have hj0 : (⟨0, by omega⟩ : Fin k) = j := Fin.ext hj.symm
          rw [hj0, Pi.single_eq_same]
          simp [hi, hj]
        · have hj0 : (⟨0, by omega⟩ : Fin k) ≠ j :=
            fun h => hj (congrArg Fin.val h).symm
          rw [Pi.single_eq_of_ne hj0]
          simp [hi, hj]
      · rw [Pi.single_eq_of_ne hs]
        have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
        simp [hi, hs0]
    · simp [hi]
  · intro p
    let i : Fin d := ⟨0, hd₁⟩
    let j := p.val.val.1
    let m := p.val.val.2
    have hij : i < j := p.property.2
    have hjm : j < m := p.property.1
    have him := hij.trans hjm
    have h := hJac ⟨(i, j, m), hij, hjm⟩
    change c (w.symm (C.coeff ⟨(j, m), hjm.le⟩).1) (v.symm (Pi.single i 1)) +
      c (w.symm (C.coeff ⟨(i, m), him.le⟩).1) (v.symm (Pi.single j 1)) +
      c (w.symm (C.coeff ⟨(i, j), hij.le⟩).1) (v.symm (Pi.single m 1)) = 0 at h
    have hj : j.val ≠ 0 := Nat.ne_of_gt hij
    have hm : m.val ≠ 0 := Nat.ne_of_gt him
    simp only [hrow, ite_eq_left (show i.val = 0 from rfl), ite_eq_right hj, ite_eq_right hm, add_zero] at h
    simpa only [Pi.single_eq_same, Pi.zero_apply, hbW, LinearEquiv.apply_symm_apply] using congrFun h 0
  · intro p hp
    obtain ⟨x, y, hlift⟩ := hLifts p hp
    have h := hstrict x y
    rw [hτW, ← hlift] at h
    exact h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_lineFourChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_lineFourChart_of_pairing
