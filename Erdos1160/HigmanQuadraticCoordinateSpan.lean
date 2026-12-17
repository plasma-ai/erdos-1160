module

public import Erdos1160.HigmanCoefficientMap
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {d : ℕ}

private theorem single_product_at_pair (p q : Idx d) :
    (Pi.single p.val.1 (1 : ZMod 2) : Fin d → ZMod 2) q.val.1 *
      (Pi.single p.val.2 (1 : ZMod 2) : Fin d → ZMod 2) q.val.2 =
      (Pi.single p (1 : ZMod 2) : Idx d → ZMod 2) q := by
  rcases p with ⟨⟨i, j⟩, hp⟩
  rcases q with ⟨⟨r, s⟩, hq⟩
  have he : (⟨(r, s), hq⟩ : Idx d) = ⟨(i, j), hp⟩ ↔ r = i ∧ s = j := by
    simp [Subtype.ext_iff]
  by_cases hi : r = i <;> by_cases hj : s = j <;> simp [he, hi, hj]

private theorem quadraticCoordinates_add_sub (v w : Fin d → ZMod 2) :
    quadraticCoordinates (v + w) - quadraticCoordinates v - quadraticCoordinates w =
      fun p => v p.val.1 * w p.val.2 + w p.val.1 * v p.val.2 := by
  funext p
  simp only [quadraticCoordinates, Pi.add_apply, Pi.sub_apply]
  ring

/-- The vectors of binary quadratic monomials span the full coefficient space. -/
theorem span_range_quadraticCoordinates (d : ℕ) :
    Submodule.span (ZMod 2) (Set.range (quadraticCoordinates (d := d))) = ⊤ := by
  let S := Submodule.span (ZMod 2) (Set.range (quadraticCoordinates (d := d)))
  have hq (v : Fin d → ZMod 2) : quadraticCoordinates v ∈ S := Submodule.subset_span ⟨v, rfl⟩
  apply top_unique
  rw [← (Pi.basisFun (ZMod 2) (Idx d)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
  rw [Pi.basisFun_apply]
  change Pi.single ⟨(i, j), hij⟩ (1 : ZMod 2) ∈ S
  by_cases he : i = j
  · subst j
    have hdiag : quadraticCoordinates (Pi.single i 1) = Pi.single ⟨(i, i), hij⟩ (1 : ZMod 2) :=
      funext (single_product_at_pair ⟨(i, i), hij⟩)
    exact hdiag ▸ hq _
  · let v : Fin d → ZMod 2 := Pi.single i 1
    let w : Fin d → ZMod 2 := Pi.single j 1
    have hp : quadraticCoordinates (v + w) - quadraticCoordinates v - quadraticCoordinates w ∈ S :=
      S.sub_mem (S.sub_mem (hq (v + w)) (hq v)) (hq w)
    rw [quadraticCoordinates_add_sub] at hp
    convert hp using 1
    funext q
    have hforward : v q.val.1 * w q.val.2 = (Pi.single ⟨(i, j), hij⟩ (1 : ZMod 2) : Idx d → ZMod 2) q :=
      single_product_at_pair ⟨(i, j), hij⟩ q
    have hreverse : w q.val.1 * v q.val.2 = 0 := by
      by_cases hr : q.val.1 = j
      · have hs : q.val.2 ≠ i := by
          intro hi
          have hji : j ≤ i := by simpa only [hr, hi] using q.property
          exact he (le_antisymm hij hji)
        simp [v, hs]
      · simp [w, hr]
    rw [hforward, hreverse, add_zero]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.span_range_quadraticCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.span_range_quadraticCoordinates
