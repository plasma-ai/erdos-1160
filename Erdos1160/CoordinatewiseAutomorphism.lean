module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Automorphisms preserving the coordinates of a direct product
-/

@[expose] public section

namespace Erdos1160

variable {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]

/-- Apply a separate automorphism to each coordinate of a product. -/
def coordinatewiseMulAut : (∀ i, MulAut (G i)) →* MulAut (∀ i, G i) where
  toFun := MulEquiv.piCongrRight
  map_one' := rfl
  map_mul' := fun _ _ => MulEquiv.ext fun _ => funext fun _ => rfl

private theorem coordinatewiseMulAut_apply_mulSingle (a : ∀ i, MulAut (G i)) (i : ι) (x : G i) :
    coordinatewiseMulAut G a (Pi.mulSingle i x) = Pi.mulSingle i (a i x) := by
  funext j
  change a j (Pi.mulSingle i x j) = Pi.mulSingle i (a i x) j
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

/-- Two coordinatewise automorphisms agree when they agree on the product. -/
theorem coordinatewiseMulAut_injective : Function.Injective (coordinatewiseMulAut G) := by
  intro a b h
  funext i
  apply MulEquiv.ext
  intro x
  have ha := congrArg (fun φ : MulAut (∀ i, G i) => φ (Pi.mulSingle i x)) h
  rw [coordinatewiseMulAut_apply_mulSingle, coordinatewiseMulAut_apply_mulSingle] at ha
  exact Pi.mulSingle_injective i ha

private noncomputable def singleRangeEquiv (i : ι) : G i ≃* (MonoidHom.mulSingle G i).range :=
  MonoidHom.ofInjective (f := MonoidHom.mulSingle G i) (Pi.mulSingle_injective i)

private noncomputable def restrictToCoordinate (φ : MulAut (∀ i, G i)) (i : ι)
    (h : (MonoidHom.mulSingle G i).range.map φ.toMonoidHom = (MonoidHom.mulSingle G i).range) :
    MulAut (G i) :=
  let e := singleRangeEquiv G i
  e.trans ((φ.subgroupMap (MonoidHom.mulSingle G i).range).trans
    ((MulEquiv.subgroupCongr h).trans e.symm))

private theorem single_restrictToCoordinate_apply
    (φ : MulAut (∀ i, G i)) (i : ι)
    (h : (MonoidHom.mulSingle G i).range.map φ.toMonoidHom = (MonoidHom.mulSingle G i).range)
    (x : G i) : Pi.mulSingle i (restrictToCoordinate G φ i h x) = φ (Pi.mulSingle i x) := by
  let e := singleRangeEquiv G i
  let f := (φ.subgroupMap (MonoidHom.mulSingle G i).range).trans (MulEquiv.subgroupCongr h)
  have h₁ : e (restrictToCoordinate G φ i h x) = f (e x) := e.apply_symm_apply _
  have h₂ := congrArg (fun y : (MonoidHom.mulSingle G i).range => (y : ∀ i, G i)) h₁
  exact h₂

/-- Preserving every singleton range is equivalent to acting coordinatewise. -/
theorem mem_range_coordinatewiseMulAut_iff [Finite ι] (φ : MulAut (∀ i, G i)) :
    φ ∈ (coordinatewiseMulAut G).range ↔
      ∀ i, (MonoidHom.mulSingle G i).range.map φ.toMonoidHom = (MonoidHom.mulSingle G i).range := by
  constructor
  · rintro ⟨a, rfl⟩ i
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨a i y, (coordinatewiseMulAut_apply_mulSingle G a i y).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨Pi.mulSingle i ((a i).symm y), ⟨_, rfl⟩, ?_⟩
      change coordinatewiseMulAut G a (Pi.mulSingle i ((a i).symm y)) = Pi.mulSingle i y
      rw [coordinatewiseMulAut_apply_mulSingle, MulEquiv.apply_symm_apply]
  · intro h
    let a : ∀ i, MulAut (G i) := fun i => restrictToCoordinate G φ i (h i)
    refine ⟨a, ?_⟩
    have he : (coordinatewiseMulAut G a).toMonoidHom = φ.toMonoidHom := by
      apply MonoidHom.pi_ext
      intro i x
      change coordinatewiseMulAut G a (Pi.mulSingle i x) = φ (Pi.mulSingle i x)
      rw [coordinatewiseMulAut_apply_mulSingle]
      exact single_restrictToCoordinate_apply G φ i (h i) x
    exact MulEquiv.ext fun x => DFunLike.congr_fun he x

end Erdos1160

/-- info: 'Erdos1160.mem_range_coordinatewiseMulAut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mem_range_coordinatewiseMulAut_iff
