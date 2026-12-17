module

public import Erdos1160.HigmanQuadraticFixedSpace
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The polarization of the universal quadratic coordinate map. -/
def quadraticPolar {d : ℕ} (v w : Fin d → ZMod 2) : Idx d → ZMod 2 :=
  quadraticCoordinates (v + w) - quadraticCoordinates v - quadraticCoordinates w

theorem quadraticPolar_apply {d : ℕ} (v w : Fin d → ZMod 2) (p : Idx d) :
    quadraticPolar v w p = v p.val.1 * w p.val.2 + w p.val.1 * v p.val.2 := by
  simp only [quadraticPolar, quadraticCoordinates, Pi.add_apply, Pi.sub_apply]
  ring

theorem quadraticPolar_sub_right {d : ℕ} (v w u : Fin d → ZMod 2) :
    quadraticPolar v (w - u) = quadraticPolar v w - quadraticPolar v u := by
  funext p
  simp only [quadraticPolar_apply, Pi.sub_apply, sub_mul, mul_sub]
  ring

theorem quadraticCoordinateMap_polar {d e : ℕ} (f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin e → ZMod 2))
    (v w : Fin d → ZMod 2) :
    quadraticCoordinateMap f (quadraticPolar v w) = quadraticPolar (f v) (f w) := by
  simp only [quadraticPolar, map_sub, quadraticCoordinateMap_apply, map_add]

theorem quadraticCoordinateEquiv_polar {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (v w : Fin d → ZMod 2) :
    quadraticCoordinateEquiv A (quadraticPolar v w) = quadraticPolar (A v) (A w) := by
  simp only [quadraticPolar, map_sub, quadraticCoordinateEquiv_apply, map_add]

/-- Products of a fixed vector and a vector in the image of the displacement
of the original change of basis lie in the image of the lifted displacement. -/
theorem quadraticPolar_mem_quadratic_range {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    {v w : Fin d → ZMod 2}
    (hv : v ∈ (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker)
    (hw : w ∈ (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).range) :
    quadraticPolar v w ∈ ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range := by
  have hA : A v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  obtain ⟨u, rfl⟩ := hw
  refine ⟨quadraticPolar v u, ?_⟩
  change quadraticCoordinateEquiv A (quadraticPolar v u) - quadraticPolar v u =
    quadraticPolar v (A u - u)
  rw [quadraticCoordinateEquiv_polar, hA, quadraticPolar_sub_right]

private theorem quadraticPolar_single_eq_single {d : ℕ} {i j : Fin d} (hij : i < j) :
    quadraticPolar (Pi.single i 1) (Pi.single j 1) = Pi.single ⟨(i, j), hij.le⟩ 1 := by
  funext p
  rw [quadraticPolar_apply]
  have he : p = (⟨(i, j), hij.le⟩ : Idx d) ↔ p.val.1 = i ∧ p.val.2 = j := by
    rw [Subtype.ext_iff]
    exact Prod.ext_iff
  have hrev : (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) p.val.1 *
      (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) p.val.2 = 0 := by
    by_cases h : p.val.1 = j
    · have h' : p.val.2 ≠ i := by
        intro h'
        exact (not_le_of_gt hij) (by simpa only [h, h'] using p.property)
      simp [h']
    · simp [h]
  rw [hrev, add_zero]
  by_cases hi : p.val.1 = i <;> by_cases hj : p.val.2 = j <;>
    simp [Pi.single_apply, he, hi, hj]

/-- Distinct unordered pairs from a linearly independent family remain
linearly independent after polarization. -/
theorem quadraticPolar_linearIndependent {d e : ℕ} {x : Fin e → Fin d → ZMod 2}
    (hx : LinearIndependent (ZMod 2) x) :
    LinearIndependent (ZMod 2) (fun p : {p : Fin e × Fin e // p.1 < p.2} =>
      quadraticPolar (x p.val.1) (x p.val.2)) := by
  let b := Pi.basisFun (ZMod 2) (Fin e)
  let f := b.constr (ZMod 2) x
  have hf : ∀ i, f (Pi.single i 1) = x i := by
    intro i
    rw [← Pi.basisFun_apply]
    exact b.constr_basis (ZMod 2) x i
  have hfi : Function.Injective f := b.injective_constr_of_linearIndependent hx
  let emb : {p : Fin e × Fin e // p.1 < p.2} ↪ Idx e := ⟨fun p => ⟨p.val, p.property.le⟩,
    fun _ _ h => Subtype.ext (congrArg (fun q : Idx e => q.val) h)⟩
  have hstd := (Pi.basisFun (ZMod 2) (Idx e)).linearIndependent.comp emb emb.injective
  have hlin := hstd.map' (quadraticCoordinateMap f)
    (LinearMap.ker_eq_bot.mpr (quadraticCoordinateMap_injective_of_injective f hfi))
  convert hlin using 1
  funext p
  change quadraticPolar (x p.val.1) (x p.val.2) = quadraticCoordinateMap f (Pi.basisFun (ZMod 2) (Idx e) (emb p))
  rw [Pi.basisFun_apply]
  change quadraticPolar (x p.val.1) (x p.val.2) =
    quadraticCoordinateMap f (Pi.single ⟨p.val, p.property.le⟩ 1)
  rw [← quadraticPolar_single_eq_single p.property, quadraticCoordinateMap_polar, hf, hf]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadraticPolar_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadraticPolar_linearIndependent
