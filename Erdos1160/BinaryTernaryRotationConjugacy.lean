module

public import Erdos1160.BinaryTernaryMovingUniform
public import Erdos1160.BinaryTernaryOrbitBasis

/-!
# Conjugacy of binary rotations

The moving dimension determines the conjugacy class of a binary
automorphism whose cube is the identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem ternaryMovingRotation_sq (A : V ≃ₗ[ZMod 2] V) (hA : A ^ 3 = 1)
    (v : ternaryMoving A) :
    ternaryMovingRotation A hA (ternaryMovingRotation A hA v) =
      -(v + ternaryMovingRotation A hA v) := by
  apply Subtype.ext
  simp only [coe_ternaryMovingRotation_apply, Submodule.coe_neg, Submodule.coe_add]
  have hv : (v : V) + A v + A (A v) = 0 := v.property
  exact eq_neg_of_add_eq_zero_right hv

private theorem exists_ternaryMoving_intertwiner {A B : V ≃ₗ[ZMod 2] V}
    (hA : A ^ 3 = 1) (hB : B ^ 3 = 1)
    (h : Module.finrank (ZMod 2) (ternaryMoving A) = Module.finrank (ZMod 2) (ternaryMoving B)) :
    ∃ e : ternaryMoving A ≃ₗ[ZMod 2] ternaryMoving B,
      ∀ v, e (ternaryMovingRotation A hA v) = ternaryMovingRotation B hB (e v) := by
  let : Module.Finite (ZMod 2) (ternaryMoving A) := Module.Finite.of_finite
  let : Module.Finite (ZMod 2) (ternaryMoving B) := Module.Finite.of_finite
  let a := ternaryMovingRotation A hA
  let b := ternaryMovingRotation B hB
  obtain ⟨k, hk⟩ := binary_fixed_free_finrank_even a (ternaryMovingRotation_cube A hA)
    (ternaryMovingRotation_free A hA)
  have hka : Module.finrank (ZMod 2) (ternaryMoving A) = 2 * k := by omega
  have hkb : Module.finrank (ZMod 2) (ternaryMoving B) = 2 * k := h.symm.trans hka
  obtain ⟨p, hp⟩ := exists_binary_ternary_orbit_basis a (ternaryMovingRotation_cube A hA)
    (ternaryMovingRotation_free A hA) hka
  obtain ⟨q, hq⟩ := exists_binary_ternary_orbit_basis b (ternaryMovingRotation_cube B hB)
    (ternaryMovingRotation_free B hB) hkb
  let e := p.equiv q (Equiv.refl _)
  have he (i : Fin k × Fin 2) : e (p i) = q i := p.equiv_apply i q (Equiv.refl _)
  have hp' (i : Fin k) : a (p (i, 1)) = -(p (i, 0) + p (i, 1)) := by
    rw [hp i]
    exact ternaryMovingRotation_sq A hA _
  have hq' (i : Fin k) : b (q (i, 1)) = -(q (i, 0) + q (i, 1)) := by
    rw [hq i]
    exact ternaryMovingRotation_sq B hB _
  have hc : e.toLinearMap.comp a.toLinearMap = b.toLinearMap.comp e.toLinearMap := by
    apply p.ext
    rintro ⟨i,j⟩
    change e (a (p (i,j))) = b (e (p (i,j)))
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [← hp i, he (i, 1), he (i, 0), hq i]
    · simp only [hp', map_neg, map_add, he, hq']
  exact ⟨e, fun v => LinearMap.congr_fun hc v⟩

private theorem ternaryRotation_apply_split (A : V ≃ₗ[ZMod 2] V) (hA : A ^ 3 = 1)
    (v : ternaryFixed A) (w : ternaryMoving A) :
    let s := Submodule.prodEquivOfIsCompl _ _ (ternaryFixed_isCompl_moving A hA)
    A (s (v, w)) = s (v, ternaryMovingRotation A hA w) := by
  change A ((v : V) + (w : V)) = (v : V) + (ternaryMovingRotation A hA w : V)
  rw [map_add, (mem_ternaryFixed_iff A v).mp v.property, coe_ternaryMovingRotation_apply]

/-- Binary rotations with the same moving dimension are linearly conjugate. -/
theorem exists_intertwiner_of_ternary_finrank_moving_eq {A B : V ≃ₗ[ZMod 2] V}
    (hA : A ^ 3 = 1) (hB : B ^ 3 = 1)
    (h : Module.finrank (ZMod 2) (ternaryMoving A) = Module.finrank (ZMod 2) (ternaryMoving B)) :
    ∃ e : V ≃ₗ[ZMod 2] V, ∀ v, e (A v) = B (e v) := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have hfa := ternaryFixed_finrank_add_moving A hA
  have hfb := ternaryFixed_finrank_add_moving B hB
  have hf : Module.finrank (ZMod 2) (ternaryFixed A) =
      Module.finrank (ZMod 2) (ternaryFixed B) := by omega
  let a := Submodule.prodEquivOfIsCompl _ _ (ternaryFixed_isCompl_moving A hA)
  let b := Submodule.prodEquivOfIsCompl _ _ (ternaryFixed_isCompl_moving B hB)
  let u := LinearEquiv.ofFinrankEq _ _ hf
  obtain ⟨v, hv⟩ := exists_ternaryMoving_intertwiner hA hB h
  let w := LinearEquiv.prodCongr u v
  let e := a.symm ≪≫ₗ w ≪≫ₗ b
  refine ⟨e, ?_⟩
  intro x
  obtain ⟨⟨y, z⟩, rfl⟩ := a.surjective x
  have ha : A (a (y, z)) = a (y, ternaryMovingRotation A hA z) :=
    ternaryRotation_apply_split A hA y z
  have hb : B (b (u y, v z)) = b (u y, ternaryMovingRotation B hB (v z)) :=
    ternaryRotation_apply_split B hB (u y) (v z)
  rw [ha]
  simp [e, w, hb, hv]

end Erdos1160

/-- info: 'Erdos1160.exists_intertwiner_of_ternary_finrank_moving_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_intertwiner_of_ternary_finrank_moving_eq
