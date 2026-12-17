module

public import Erdos1160.SemidirectExtensionSection
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Evaluating complement words in semidirect extension sections
-/

@[expose] public section

namespace GroupExtension

variable {N E H T I : Type*} [Group N] [Group E] [Group H] [Group T]
variable {φ : T →* MulAut H}

private theorem lift_word_commutes (α : H →* E) (z : I → T) (l : I → E)
    (hc : ∀ i h, l i * α h = α (φ (z i) h) * l i) (w : FreeGroup I) (h : H) :
    FreeGroup.lift l w * α h = α (φ (FreeGroup.lift z w) h) * FreeGroup.lift l w := by
  induction w using FreeGroup.induction_on generalizing h with
  | one => simp
  | of i => simpa only [FreeGroup.lift_apply_of] using hc i h
  | inv_of i _ =>
    rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, map_inv]
    let u := (φ (z i))⁻¹ h
    have hu : φ (z i) u = h := (φ (z i)).apply_symm_apply h
    have hh := hc i u
    rw [hu] at hh
    change (l i)⁻¹ * α h = α u * (l i)⁻¹
    calc
      _ = ((l i)⁻¹ * α h * l i) * (l i)⁻¹ := by group
      _ = _ := by rw [mul_assoc (l i)⁻¹, ← hh]; group
  | mul u v hu hv =>
    rw [map_mul (FreeGroup.lift l), map_mul (FreeGroup.lift z), map_mul φ, MulAut.mul_apply,
      mul_assoc, hv, ← mul_assoc, hu, mul_assoc]

/-- Word evaluation extends compatible complement generator lifts to the
section used in the compressed count. -/
def semidirectSectionOfGeneratorLifts (S : GroupExtension N E (H ⋊[φ] T))
    (α : H →* E) (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h)
    (z : I → T) (word : T → FreeGroup I) (hw : ∀ t, FreeGroup.lift z (word t) = t)
    (h1 : word 1 = 1) (l : I → E)
    (hl : ∀ i, S.rightHom (l i) = SemidirectProduct.inr (z i))
    (hc : ∀ i h, l i * α h = α (φ (z i) h) * l i) : S.SemidirectSection where
  normalLift := α
  normalLift_rightHom := hα
  complementLift t := FreeGroup.lift l (word t)
  complementLift_rightHom t := by
    have he : S.rightHom.comp (FreeGroup.lift l) =
        (SemidirectProduct.inr (φ := φ)).comp (FreeGroup.lift z) := by
      apply FreeGroup.lift.symm.injective
      funext i
      simpa only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
        FreeGroup.lift_apply_of] using hl i
    change (S.rightHom.comp (FreeGroup.lift l)) (word t) = SemidirectProduct.inr t
    rw [he, MonoidHom.comp_apply, hw]
  complementLift_one := by rw [h1, map_one]
  commute t h := by
    simpa only [hw] using lift_word_commutes α z l hc (word t) h

end GroupExtension

/-- info: 'GroupExtension.semidirectSectionOfGeneratorLifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.semidirectSectionOfGeneratorLifts
