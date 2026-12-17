module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Hall-Witt comparison for paired Sims words
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {P A : Type*} [Group P] [CommGroup A]
variable {R S : Subgroup P} [S.Normal]

/-- The actual commutator of a second-layer element with an ambient element,
regarded as an element of the comparison subgroup. -/
def simsComparisonCommutator (hRS : ⁅R, ⊤⁆ ≤ S) (u : R) (x : P) : S :=
  ⟨⁅(u : P), x⁆, hRS (commutator_mem_commutator u.property (mem_top x))⟩

/-- A conjugation-invariant character of the comparison subgroup makes the
mixed commutator multiplicative in its ambient argument. -/
def simsComparisonRight (hRS : ⁅R, ⊤⁆ ≤ S) (χ : S →* A)
    (hχ : ∀ (p : P) (s : S), χ (MulAut.conjNormal p s) = χ s)
    (u : R) : P →* A where
  toFun x := χ (simsComparisonCommutator hRS u x)
  map_one' := by
    change χ (simsComparisonCommutator hRS u 1) = 1
    have h : simsComparisonCommutator hRS u 1 = 1 :=
      Subtype.ext (commutatorElement_one_right (u : P))
    rw [h, map_one]
  map_mul' x y := by
    have he : simsComparisonCommutator hRS u (x * y) =
        simsComparisonCommutator hRS u x *
          MulAut.conjNormal x (simsComparisonCommutator hRS u y) := by
      apply Subtype.ext
      change ⁅(u : P), x * y⁆ = ⁅(u : P), x⁆ *
        (MulAut.conjNormal x (simsComparisonCommutator hRS u y) : P)
      simp only [MulAut.conjNormal_apply, commutatorElement_mul_right_eq_mul_conj,
        simsComparisonCommutator, mul_assoc]
    change χ (simsComparisonCommutator hRS u (x * y)) = _
    rw [he, map_mul, hχ]

/-- The same difference character makes the mixed commutator multiplicative
in the second-layer argument. -/
def simsComparisonLeft (hRS : ⁅R, ⊤⁆ ≤ S) (χ : S →* A)
    (hχ : ∀ (p : P) (s : S), χ (MulAut.conjNormal p s) = χ s)
    (x : P) : R →* A where
  toFun u := χ (simsComparisonCommutator hRS u x)
  map_one' := by
    change χ (simsComparisonCommutator hRS 1 x) = 1
    have h : simsComparisonCommutator hRS 1 x = 1 :=
      Subtype.ext (commutatorElement_one_left x)
    rw [h, map_one]
  map_mul' u v := by
    have he : simsComparisonCommutator hRS (u * v) x =
        MulAut.conjNormal (u : P) (simsComparisonCommutator hRS v x) *
          simsComparisonCommutator hRS u x := by
      apply Subtype.ext
      change ⁅(u : P) * (v : P), x⁆ =
        (MulAut.conjNormal (u : P) (simsComparisonCommutator hRS v x) : P) * ⁅(u : P), x⁆
      simpa only [MulAut.conjNormal_apply, simsComparisonCommutator] using
        commutatorElement_mul_left_eq_conj_mul (u : P) (v : P) x
    change χ (simsComparisonCommutator hRS (u * v) x) = _
    rw [he, map_mul, hχ, mul_comm]

/-- A conjugation-invariant difference character satisfies the cyclic
identity on the three actual nested commutator words. -/
theorem simsComparison_hallWitt (hR : commutator P ≤ R) (hRS : ⁅R, ⊤⁆ ≤ S)
    (χ : S →* A) (hχ : ∀ (p : P) (s : S), χ (MulAut.conjNormal p s) = χ s)
    (x y z : P) :
    let c (a b : P) : R :=
      ⟨⁅a, b⁆, hR (commutator_mem_commutator (mem_top a) (mem_top b))⟩
    χ (simsComparisonCommutator hRS (c x y) z) *
      χ (simsComparisonCommutator hRS (c y z) x) *
      χ (simsComparisonCommutator hRS (c z x) y) = 1 := by
  let c (a b : P) : R :=
    ⟨⁅a, b⁆, hR (commutator_mem_commutator (mem_top a) (mem_top b))⟩
  have hconj (u : R) (a b : P) :
      χ (simsComparisonCommutator hRS u (a * b * a⁻¹)) =
        χ (simsComparisonCommutator hRS u b) := by
    let f := simsComparisonRight hRS χ hχ u
    change f (a * b * a⁻¹) = f b
    rw [map_mul, map_mul, map_inv, mul_comm (f a) (f b), mul_inv_cancel_right]
  have he : simsComparisonCommutator hRS (c x y) (y * z * y⁻¹) *
      simsComparisonCommutator hRS (c y z) (z * x * z⁻¹) *
      simsComparisonCommutator hRS (c z x) (x * y * x⁻¹) = 1 :=
    Subtype.ext (commutatorElement_commutatorElement_conj_mul x y z)
  simpa only [map_mul, map_one, hconj] using congrArg χ he

/-- The mixed character factors through a marked second-layer quotient when
all changes of its representatives lie in the comparison subgroup. -/
theorem exists_simsComparisonSlice {W : Type*} [Group W]
    (hRS : ⁅R, ⊤⁆ ≤ S) (χ : S →* A)
    (hχ : ∀ (p : P) (s : S), χ (MulAut.conjNormal p s) = χ s)
    (π : R →* W) (hπ : Function.Surjective π) (hker : π.ker.map R.subtype ≤ S)
    (x : P) :
    ∃ δ : W →* A, ∀ u : R,
      δ (π u) = χ (simsComparisonCommutator hRS u x) := by
  let f := simsComparisonLeft hRS χ hχ x
  have hf : π.ker ≤ f.ker := by
    intro u hu
    let a : S := ⟨(u : P), hker (mem_map_of_mem R.subtype hu)⟩
    have he : simsComparisonCommutator hRS u x = a * MulAut.conjNormal x (a⁻¹) := by
      apply Subtype.ext
      change ⁅(u : P), x⁆ = (u : P) * (MulAut.conjNormal x (a⁻¹) : P)
      rw [MulAut.conjNormal_apply, commutatorElement_def]
      simp only [a, coe_inv, mul_assoc]
    change χ (simsComparisonCommutator hRS u x) = 1
    rw [he, map_mul, hχ, map_inv, mul_inv_cancel]
  let e := QuotientGroup.liftEquiv π.ker hπ rfl
  let g := QuotientGroup.lift π.ker f hf
  refine ⟨g.comp e.symm.toMonoidHom, fun u => ?_⟩
  have he : e (QuotientGroup.mk' π.ker u) = π u := rfl
  change g (e.symm (π u)) = _
  rw [← he, MulEquiv.symm_apply_apply]
  rfl

/-- The factored difference slices satisfy the exact cyclic equation on raw
brackets of the marked generators. -/
theorem exists_simsComparisonSlices {W : Type*} [Group W] {s : ℕ}
    (hR : commutator P ≤ R) (hRS : ⁅R, ⊤⁆ ≤ S)
    (χ : S →* A) (hχ : ∀ (p : P) (s : S), χ (MulAut.conjNormal p s) = χ s)
    (π : R →* W) (hπ : Function.Surjective π) (hker : π.ker.map R.subtype ≤ S)
    (x : Fin s → P) :
    let c (i j : Fin s) : R :=
      ⟨⁅x i, x j⁆, hR (commutator_mem_commutator (mem_top (x i)) (mem_top (x j)))⟩
    ∃ δ : Fin s → W →* A,
      (∀ k (u : R), δ k (π u) = χ (simsComparisonCommutator hRS u (x k))) ∧
      ∀ i j k, δ k (π (c i j)) * δ i (π (c j k)) * δ j (π (c k i)) = 1 := by
  classical
  let c (i j : Fin s) : R :=
    ⟨⁅x i, x j⁆, hR (commutator_mem_commutator (mem_top (x i)) (mem_top (x j)))⟩
  choose δ hδ using fun k => exists_simsComparisonSlice hRS χ hχ π hπ hker (x k)
  refine ⟨δ, hδ, fun i j k => ?_⟩
  change δ k (π (c i j)) * δ i (π (c j k)) * δ j (π (c k i)) = 1
  simp only [hδ]
  exact simsComparison_hallWitt hR hRS χ hχ (x i) (x j) (x k)

end Erdos1160.Higman
