module

public import Erdos1160.BinarySurjectionCoordinates
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Coordinate splitting for binary actions

A linear splitting of the map onto the action image fixes which standard
basis vectors can act nontrivially.
-/

@[expose] public section

namespace Erdos1160

/-- After a change of source coordinates, an elementary abelian action
reads its first coordinates in a prescribed model of the image. -/
theorem exists_binary_action_coordinates {M : Type*} [Group M] {d r : ℕ}
    (φ : Multiplicative (Fin d → ZMod 2) →* M)
    (k : φ.range ≃* Multiplicative (Fin r → ZMod 2)) :
    ∃ (hr : r ≤ d) (e : Multiplicative (Fin d → ZMod 2) ≃* Multiplicative (Fin d → ZMod 2)),
      ∀ x : Fin d → ZMod 2, ∀ i : Fin r,
        (Multiplicative.toAdd (k (φ.rangeRestrict (e (Multiplicative.ofAdd x))))) i =
          x (Fin.castLE hr i) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ψ := k.toMonoidHom.comp φ.rangeRestrict
  let f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    (AddMonoidHom.toMultiplicative.symm ψ).toZModLinearMap 2
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨x, hx⟩ := k.surjective.comp φ.rangeRestrict_surjective (Multiplicative.ofAdd b)
    exact ⟨Multiplicative.toAdd x, congrArg Multiplicative.toAdd hx⟩
  have hd : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := by simp
  obtain ⟨hr, L, hL⟩ := Higman.exists_binary_coordinate_equiv_of_surjective hd f hf
  let e : Multiplicative (Fin d → ZMod 2) ≃* Multiplicative (Fin d → ZMod 2) :=
    L.symm.toAddEquiv.toMultiplicative
  refine ⟨hr, e, fun x i => ?_⟩
  change f (L.symm x) i = x (Fin.castLE hr i)
  rw [hL, L.apply_symm_apply]

/-- An action with an image of order four has two active involutions after
a change of binary coordinates. All remaining standard basis vectors act trivially. -/
theorem exists_two_active_binary_action {M : Type*} [Group M] (d : ℕ)
    (φ : Multiplicative (Fin (d + 2) → ZMod 2) →* M) (hφ : Nat.card φ.range = 4) :
    ∃ (e : Multiplicative (Fin (d + 2) → ZMod 2) ≃* Multiplicative (Fin (d + 2) → ZMod 2))
      (α β : M), α ≠ 1 ∧ β ≠ 1 ∧ α ≠ β ∧ α ^ 2 = 1 ∧ β ^ 2 = 1 ∧
      φ (e (Multiplicative.ofAdd (Pi.single 0 1))) = α ∧
      φ (e (Multiplicative.ofAdd (Pi.single 1 1))) = β ∧
      ∀ i : Fin (d + 2), 2 ≤ i.val →
        φ (e (Multiplicative.ofAdd (Pi.single i 1))) = 1 := by
  let V := Fin (d + 2) → ZMod 2
  have hsq (q : Multiplicative V) : q ^ 2 = 1 := by
    rw [pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change Multiplicative.toAdd q i + Multiplicative.toAdd q i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hrange (a : φ.range) : a ^ 2 = 1 := by
    obtain ⟨q, rfl⟩ := φ.rangeRestrict_surjective a
    rw [← map_pow, hsq, map_one]
  let : Finite φ.range := Nat.finite_of_card_ne_zero (by rw [hφ]; decide)
  have hne : Monoid.exponent φ.range ≠ 1 := by
    intro h
    have hcard := Finite.card_le_one_iff_subsingleton.mpr (Monoid.exp_eq_one_iff.mp h)
    omega
  let : IsKleinFour φ.range :=
    ⟨hφ, ((Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hrange)).resolve_left hne⟩
  obtain ⟨k₀⟩ : Nonempty (φ.range ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
    IsKleinFour.nonempty_mulEquiv
  let k₁ : Multiplicative (Fin 2 → ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv.toMultiplicative
  let k := k₀.trans k₁.symm
  obtain ⟨hr, e, he⟩ := exists_binary_action_coordinates φ k
  let a := φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single 0 1)))
  let b := φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single 1 1)))
  have hzero : Fin.castLE hr (0 : Fin 2) = 0 := by rfl
  have hone : Fin.castLE hr (1 : Fin 2) = 1 := by rfl
  have ha : Multiplicative.toAdd (k a) 0 = 1 := by
    rw [he, hzero, Pi.single_eq_same]
  have hb : Multiplicative.toAdd (k b) 1 = 1 := by
    rw [he, hone, Pi.single_eq_same]
  have hb₀ : Multiplicative.toAdd (k b) 0 = 0 := by
    rw [he, hzero, Pi.single_eq_of_ne (Fin.zero_ne_one : (0 : Fin (d + 2)) ≠ 1)]
  refine ⟨e, a.val, b.val, ?_, ?_, ?_, congrArg Subtype.val (hrange a),
    congrArg Subtype.val (hrange b), rfl, rfl, ?_⟩
  · intro h
    rw [show a = 1 from Subtype.ext h, map_one] at ha
    exact (by decide : (0 : ZMod 2) ≠ 1) ha
  · intro h
    rw [show b = 1 from Subtype.ext h, map_one] at hb
    exact (by decide : (0 : ZMod 2) ≠ 1) hb
  · intro h
    rw [show a = b from Subtype.ext h, hb₀] at ha
    exact (by decide : (0 : ZMod 2) ≠ 1) ha
  · intro i hi
    have hk : k (φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single i 1)))) = 1 := by
      apply Multiplicative.toAdd.injective
      funext j
      rw [he]
      change (Pi.single i (1 : ZMod 2) : Fin (d + 2) → ZMod 2) (Fin.castLE hr j) = 0
      apply Pi.single_eq_of_ne
      intro hj
      have hval := congrArg Fin.val hj
      change j.val = i.val at hval
      omega
    exact congrArg Subtype.val (k.injective (hk.trans (map_one k).symm))

end Erdos1160

/-- info: 'Erdos1160.exists_two_active_binary_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_two_active_binary_action
