module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace Erdos1160

/-- An embedding and a linear retraction onto its source. -/
def LinearRetract (R : Type) [Ring R] (X W : Type) [AddCommGroup X] [AddCommGroup W]
    [Module R X] [Module R W] : Prop :=
  ∃ (i : X →ₗ[R] W) (r : W →ₗ[R] X), Function.LeftInverse r i

namespace LinearRetract

variable {R W X U V Y : Type} [Ring R] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module R Y]

theorem trans (h : LinearRetract R U X) (k : LinearRetract R X W) : LinearRetract R U W := by
  obtain ⟨i,r,h⟩ := h
  obtain ⟨j,s,k⟩ := k
  exact ⟨j.comp i, r.comp s, k.comp h⟩

theorem finite_source [Finite W] (h : LinearRetract R X W) : Finite X := by
  obtain ⟨i,_,h⟩ := h
  exact Finite.of_injective i h.injective

/-- Splitting off the image identifies the complement with the kernel of the retraction. -/
def prodKerEquiv (i : X →ₗ[R] W) (r : W →ₗ[R] X) (h : Function.LeftInverse r i) :
    (X × LinearMap.ker r) ≃ₗ[R] W where
  toFun v := i v.1 + v.2
  map_add' x y := by simp [add_add_add_comm]
  map_smul' a z := by simp [smul_add]
  invFun w := (r w, ⟨w - i (r w), by simp [LinearMap.mem_ker, h _]⟩)
  left_inv := by
    rintro ⟨x, y⟩
    have hy : r y.val = 0 := y.property
    apply Prod.ext
    · simp [h x, hy]
    · apply Subtype.ext
      simp [h x, hy]
  right_inv w := by simp

private theorem unit_or_unit_of_minimal [Finite W] [Finite U]
    (hUW : LinearRetract R U W)
    (hmin : ∀ (T : ModuleCat.{0} R), LinearRetract R T W → 1 < Nat.card T → Nat.card U ≤ Nat.card T)
    (a b : Module.End R U) (hab : a + b = 1) : Function.Bijective a ∨ Function.Bijective b := by
  classical
  let : IsNoetherian R U := isNoetherian_of_finite R U
  let : IsArtinian R U := isArtinian_of_finite
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp a.eventually_isCompl_ker_pow_range_pow
  let n := k+1
  let K := LinearMap.ker (a ^ n)
  let J := LinearMap.range (a ^ n)
  have hc : IsCompl K J := hk _ (by dsimp [n]; omega)
  by_cases hK : K = ⊥
  · have hinj : Function.Injective (a ^ n) := LinearMap.ker_eq_bot.mp hK
    refine Or.inl (Finite.injective_iff_bijective.mp ?_)
    intro x y h
    apply hinj
    change (a ^ (k + 1)) x = (a ^ (k + 1)) y
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h]
  · have hp : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
    have hret : LinearRetract R K U := ⟨K.subtype, K.projectionOnto J hc, K.projectionOnto_apply_left hc⟩
    have hle := hmin (ModuleCat.of R K) (hret.trans hUW) (Finite.one_lt_card_iff_nontrivial.mpr hp)
    have hsur : Function.Surjective K.subtype := (K.subtype_injective.bijective_of_nat_card_le hle).surjective
    have hnil : IsNilpotent a := ⟨n, LinearMap.ext fun x => by
      obtain ⟨y,rfl⟩ := hsur x
      exact y.property⟩
    have hb : b = 1-a := eq_sub_of_add_eq' hab
    exact Or.inr ((Module.End.isUnit_iff _).mp (hb ▸ hnil.isUnit_one_sub))

/-- A nonzero finite module has a summand with the binary local endomorphism property. -/
theorem exists_local_factor (W : ModuleCat.{0} R) [Finite W] (hW : 1 < Nat.card W) :
    ∃ (U V : ModuleCat.{0} R), 1 < Nat.card U ∧ Finite U ∧ Finite V ∧
      Nonempty ((U × V) ≃ₗ[R] W) ∧
      ∀ a b : Module.End R U, a + b = 1 → Function.Bijective a ∨ Function.Bijective b := by
  classical
  let P (k : ℕ) := ∃ T : ModuleCat.{0} R, LinearRetract R T W ∧ Nat.card T = k ∧ 1 < k
  have hex : ∃ k, P k := ⟨_, W, ⟨LinearMap.id, LinearMap.id, fun _ => rfl⟩, rfl, hW⟩
  obtain ⟨U, hU, hcard, hpos⟩ := Nat.find_spec hex
  let : Finite U := hU.finite_source
  have hmin (T : ModuleCat.{0} R) (hT : LinearRetract R T W) (ht : 1 < Nat.card T) :
      Nat.card U ≤ Nat.card T := hcard.trans_le (Nat.find_min' hex ⟨T,hT,rfl,ht⟩)
  obtain ⟨i,r,hi⟩ := hU
  exact ⟨U, ModuleCat.of R (LinearMap.ker r), hcard.symm ▸ hpos, inferInstance, inferInstance,
    ⟨prodKerEquiv i r hi⟩, unit_or_unit_of_minimal ⟨i,r,hi⟩ hmin⟩

end LinearRetract
end Erdos1160
