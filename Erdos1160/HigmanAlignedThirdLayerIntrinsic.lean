module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanAlignedThirdLayer
public import Erdos1160.BinarySurjectionCoordinates

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A factored commutator pairing with two independent output coordinates
admits a chart whose two scalar actions have the same active generator. -/
theorem exists_alignedFourChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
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
      (a : V →ₗ[ZMod 2] ZMod 2) (b : W →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      a ≠ 0 → Function.Surjective b → (∀ w v, c w v = a v • b w) →
      ∃ hk' : 2 ≤ k, HasAlignedFourChart d hk' G := by
  dsimp only
  intro e c a b hc ha hb hfac
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  have ha₁ : ∃ v, a v = 1 := by
    by_contra! hn
    apply ha
    ext v
    exact (zmod_two_cases (a v)).resolve_right (hn v)
  let A : V →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => a)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨v, hv⟩ := ha₁
    refine ⟨f 0 • v, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change a (f 0 • v) = f i
    simp [hv, hi]
  obtain ⟨hd₁, v, hv⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  obtain ⟨hk₂, w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk b hb
  have hrow (u : W) (i : Fin d) :
      c u (v.symm (Pi.single i 1)) = if i.val = 0 then b u else 0 := by
    have hcoord : a (v.symm (Pi.single i 1)) = (Pi.single i 1 : Fin d → ZMod 2) (Fin.castLE hd₁ 0) := by
      exact (hv _ 0).trans (congrFun (v.apply_symm_apply _) _)
    rw [hfac, hcoord]
    by_cases hi : i.val = 0 <;> simp [Pi.single_apply, Fin.ext_iff, eq_comm, hi]
  obtain ⟨C, hAct, hJac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  refine ⟨hk₂, C, ⟨?_, ?_⟩, hChart⟩
  · intro i j s
    rw [hAct, hrow]
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, hw, LinearEquiv.apply_symm_apply]
      simp [Pi.single_apply, Fin.ext_iff, eq_comm, hi]
    · simp [hi]
  · intro p s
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
    have h' := congrFun h s
    rw [hw, LinearEquiv.apply_symm_apply, Pi.zero_apply] at h'
    exact h'

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_alignedFourChart_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_alignedFourChart_of_pairing
