module

public import Erdos1160.BinarySurjectionCoordinates
public import Erdos1160.HigmanJacobiRank

import Erdos1160.HigmanBinaryRankOnePencil
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A rank-one pairing and an independent functional on its lower space
can be placed in the first and second coordinates, respectively. -/
theorem exists_cyclic_rankOne_bases_for_strictFunctional
    {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] {d k : ℕ}
    (hd : Module.finrank (ZMod 2) V = d) (hk : Module.finrank (ZMod 2) W = k)
    (a : V →ₗ[ZMod 2] ZMod 2) (b τ : W →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hτ : τ ≠ 0) (hτb : τ ≠ b) :
    ∃ (_ : 1 ≤ d) (hk₂ : 2 ≤ k) (v : V ≃ₗ[ZMod 2] (Fin d → ZMod 2))
      (w : W ≃ₗ[ZMod 2] (Fin k → ZMod 2)),
      (∀ i u, a (v.symm (Pi.single i 1)) * b u =
        diagonalCommutatorPairing (show 1 ≤ k by omega) i (w u)) ∧
      ∀ u, τ u = w u ⟨1, by omega⟩ := by
  let A : V →ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearMap.pi (fun _ => a)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨v, hv⟩ := exists_binary_evaluation_one a ha
    refine ⟨f 0 • v, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    change a (f 0 • v) = f i
    simp [hv, hi]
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
  obtain ⟨hd₁, v, hv⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  obtain ⟨hk₂, w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk B hB
  refine ⟨hd₁, hk₂, v, w, ?_, fun u => hw u 1⟩
  intro i u
  have hbW : b u = w u ⟨0, by omega⟩ := hw u 0
  have hcoord : a (v.symm (Pi.single i 1)) = (Pi.single i 1 : Fin d → ZMod 2) (Fin.castLE hd₁ 0) :=
    (hv _ 0).trans (congrFun (v.apply_symm_apply _) _)
  rw [hcoord]
  by_cases hi : i.val = 0
  · have hlt : i.val < 1 := by omega
    have hEq : (Fin.castLE hd₁ (0 : Fin 1)) = i := Fin.ext hi.symm
    rw [hEq, Pi.single_eq_same, one_mul, diagonalCommutatorPairing, dite_eq_left hlt]
    exact hbW.trans (congrArg (w u) (Fin.ext hi.symm))
  · have hlt : ¬ i.val < 1 := by omega
    have hne : (Fin.castLE hd₁ (0 : Fin 1)) ≠ i := fun h => hi (congrArg Fin.val h).symm
    rw [Pi.single_eq_of_ne hne, zero_mul, diagonalCommutatorPairing, dite_eq_right hlt]
    rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_cyclic_rankOne_bases_for_strictFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_cyclic_rankOne_bases_for_strictFunctional
