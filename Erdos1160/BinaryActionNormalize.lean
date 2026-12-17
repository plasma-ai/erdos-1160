module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A change of coordinates for a binary action with image of order two

A surjection to the binary field can be turned into its first coordinate by
an involutory linear map of the source.
-/

@[expose] public section

namespace Erdos1160

private theorem binary_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x

private theorem binary_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- A surjection from a nonempty binary coordinate space to the binary field
is the first coordinate after an invertible linear change of variables. -/
theorem exists_binary_linear_first_coordinate (d : ℕ)
    (f : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hf : Function.Surjective f) :
    ∃ e : (Fin (d + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2),
      ∀ x, f (e x) = x 0 := by
  let V := Fin (d + 1) → ZMod 2
  let u : V := Pi.single 0 1
  have hu : u 0 = 1 := Pi.single_eq_same _ _
  obtain ⟨w, hw⟩ := hf 1
  have hchoose : ∃ v : V, f v = 1 ∧ v 0 = 1 := by
    rcases binary_eq_zero_or_one (w 0) with h | h
    · rcases binary_eq_zero_or_one (f u) with h' | h'
      · exact ⟨w + u, by rw [map_add, hw, h', add_zero],
          by change w 0 + u 0 = 1; rw [h, hu, zero_add]⟩
      · exact ⟨u, h', hu⟩
    · exact ⟨w, hw, h⟩
  obtain ⟨v, hfv, hv⟩ := hchoose
  let t : V →ₗ[ZMod 2] ZMod 2 := f + LinearMap.proj 0
  have ht : t v = 0 := by
    change f v + v 0 = 0
    rw [hfv, hv, binary_add_self]
  let s : V →ₗ[ZMod 2] V := LinearMap.id + t.smulRight v
  have hs (x : V) : s x = x + t x • v := rfl
  have hts (x : V) : t (s x) = t x := by
    rw [hs, map_add, map_smul, ht, smul_zero, add_zero]
  have hi : Function.Involutive s := by
    intro x
    rw [hs (s x), hts, hs x, add_assoc, ← add_smul, binary_add_self, zero_smul, add_zero]
  refine ⟨LinearEquiv.ofBijective s hi.bijective, fun x => ?_⟩
  change f (s x) = x 0
  rw [hs, map_add, map_smul, hfv, smul_eq_mul, mul_one]
  change f x + (f x + x 0) = x 0
  rw [← add_assoc, binary_add_self, zero_add]

/-- An action of a binary coordinate group with image of order two has one
active generator after a change of coordinates. -/
theorem exists_single_active_binary_action {M : Type*} [Group M] (d : ℕ)
    (φ : Multiplicative (Fin (d + 1) → ZMod 2) →* M) (hφ : Nat.card φ.range = 2) :
    ∃ (e : Multiplicative (Fin (d + 1) → ZMod 2) ≃* Multiplicative (Fin (d + 1) → ZMod 2))
      (α : M), α ≠ 1 ∧ α ^ 2 = 1 ∧
      φ (e (Multiplicative.ofAdd (Pi.single 0 1))) = α ∧
      ∀ i : Fin (d + 1), i ≠ 0 → φ (e (Multiplicative.ofAdd (Pi.single i 1))) = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin (d + 1) → ZMod 2
  let B := Multiplicative (ZMod 2)
  have hB : Nat.card B = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let k : φ.range ≃* B := mulEquivOfPrimeCardEq hφ hB
  let ψ := k.toMonoidHom.comp φ.rangeRestrict
  let f : V →ₗ[ZMod 2] ZMod 2 := (AddMonoidHom.toMultiplicative.symm ψ).toZModLinearMap 2
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨x, hx⟩ := k.surjective.comp φ.rangeRestrict_surjective (Multiplicative.ofAdd b)
    exact ⟨Multiplicative.toAdd x, congrArg Multiplicative.toAdd hx⟩
  obtain ⟨L, hL⟩ := exists_binary_linear_first_coordinate d f hf
  let e : Multiplicative V ≃* Multiplicative V := L.toAddEquiv.toMultiplicative
  let a := k.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have he (x : V) : k (φ.rangeRestrict (e (Multiplicative.ofAdd x))) = Multiplicative.ofAdd (x 0) :=
    congrArg Multiplicative.ofAdd (hL x)
  refine ⟨e, a.val, ?_, ?_, ?_, ?_⟩
  · intro h
    have ha : a = 1 := Subtype.ext h
    have h' : Multiplicative.ofAdd (1 : ZMod 2) = (1 : B) :=
      (k.apply_symm_apply _).symm.trans ((congrArg (fun z : φ.range => k z) ha).trans (map_one k))
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h'
  · have ha : a ^ 2 = 1 := by
      apply k.injective
      rw [map_pow, map_one, show k a = Multiplicative.ofAdd (1 : ZMod 2) from k.apply_symm_apply _]
      decide
    exact congrArg Subtype.val ha
  · have h := he (Pi.single 0 1)
    rw [Pi.single_eq_same] at h
    have ha := k.injective (h.trans (k.apply_symm_apply _).symm)
    exact congrArg Subtype.val ha
  · intro i hi
    have h := he (Pi.single i 1)
    rw [Pi.single_eq_of_ne hi.symm] at h
    have ha : φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single i 1))) = 1 :=
      k.injective (h.trans (map_one k).symm)
    exact congrArg Subtype.val ha

end Erdos1160

/-- info: 'Erdos1160.exists_single_active_binary_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_single_active_binary_action
