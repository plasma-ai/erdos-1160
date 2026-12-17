module

public import Erdos1160.BinarySurjectionCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic.Abel

/-!
# Binary kernel coordinates for a common image line

The functionals in a chosen dual basis determine coordinates after the
first one. A transvection sends the common image vector to the first
basis vector while preserving those coordinates.
-/

@[expose] public section

namespace Erdos1160

local notation "𝔽₂" => ZMod 2
local notation "V" => (Fin 5 → 𝔽₂)

/-- A dual basis vanishing on `u` gives coordinates following the coordinate
along `u`. -/
theorem exists_rankFive_thirtyTwo_line_kernel_coordinates {r : ℕ}
    (W : Submodule 𝔽₂ (Module.Dual 𝔽₂ V))
    (b : Module.Basis (Fin r) 𝔽₂ W) (u : V) (hu : ∀ w : W, w.val u = 0)
    (f : V →ₗ[𝔽₂] 𝔽₂) (hf : f u = 1) :
    ∃ (hr : r + 1 ≤ 5) (e : V ≃ₗ[𝔽₂] V),
      e u = Pi.single 0 1 ∧
        ∀ z (i : Fin r), (b i).val z = e z (Fin.castLE hr i.succ) := by
  let g : V →ₗ[𝔽₂] (Fin (r + 1) → 𝔽₂) :=
    LinearMap.pi (Fin.cases f (fun i => (b i).val))
  have hg0 (z : V) : g z 0 = f z := rfl
  have hgs (z : V) (i : Fin r) : g z i.succ = (b i).val z := rfl
  have hg : Function.Surjective g := by
    intro z
    let t : Module.Dual 𝔽₂ W := b.constr 𝔽₂ fun i => z i.succ
    let v := (Module.evalEquiv 𝔽₂ V).symm (Subspace.dualLift W t)
    have hv (i : Fin r) : (b i).val v = z i.succ := by
      change (b i).val ((Module.evalEquiv 𝔽₂ V).symm (Subspace.dualLift W t)) = _
      rw [Module.apply_evalEquiv_symm_apply, Subspace.dualLift_of_subtype]
      exact b.constr_basis 𝔽₂ _ i
    let c := z 0 - f v
    refine ⟨v + c • u, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hg0, map_add, map_smul, hf, smul_eq_mul, mul_one]
      dsimp [c]
      abel
    · rw [hgs, map_add, map_smul, hu, smul_zero, add_zero, hv]
  obtain ⟨hr, e, he⟩ := Higman.exists_binary_coordinate_equiv_of_surjective
    (d := 5) (by simp) g hg
  have he0 : e u 0 = 1 := (he u 0).symm.trans ((hg0 u).trans hf)
  let w : V := Pi.single 0 1 - e u
  let p : Module.Dual 𝔽₂ V := LinearMap.proj 0
  have hw : p w = 0 := by
    change (Pi.single (0 : Fin 5) 1 : V) 0 - e u 0 = 0
    rw [Pi.single_eq_same, he0, sub_self]
  let s := LinearEquiv.transvection hw
  refine ⟨hr, e.trans s, ?_, fun z i => ?_⟩
  · change s (e u) = Pi.single 0 1
    rw [LinearEquiv.transvection.apply]
    change e u + e u 0 • w = Pi.single 0 1
    rw [he0, one_smul]
    change e u + (Pi.single 0 1 - e u) = Pi.single 0 1
    rw [add_comm, sub_add_cancel]
  · let j := Fin.castLE hr i.succ
    have hj : j ≠ 0 := by
      intro h
      have hval : i.val + 1 = 0 := congrArg (fun k : Fin 5 => k.val) h
      omega
    have hez : e u j = 0 := (he u i.succ).symm.trans ((hgs u i).trans (hu (b i)))
    have hwj : w j = 0 := by
      change (Pi.single (0 : Fin 5) 1 : V) j - e u j = 0
      rw [Pi.single_eq_of_ne hj, hez, sub_zero]
    change (b i).val z = s (e z) j
    rw [LinearEquiv.transvection.apply]
    change (b i).val z = e z j + e z 0 * w j
    rw [hwj, mul_zero, add_zero]
    exact (hgs z i).symm.trans (he z i.succ)

end Erdos1160

/-- info: 'Erdos1160.exists_rankFive_thirtyTwo_line_kernel_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rankFive_thirtyTwo_line_kernel_coordinates
