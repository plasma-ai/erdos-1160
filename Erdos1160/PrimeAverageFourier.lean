module

public import Erdos1160.PrimeFusionTransform

import Mathlib.RepresentationTheory.Character

/-!
# Integral Fourier multiplicities of averaged prime-order columns

Twist the restriction to the direct product by the inverse of a linear
character on its cyclic factor. The invariant dimension of this twist
is the corresponding Fourier coefficient.
-/

@[expose] public section

open Finset LinearMap Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

private theorem expand_fourier (T : R → ℂ) (m : R → ℕ)
    (hm : ∀ j, ∑ a, phase (-j) a * T a = p * (m j : ℂ)) (a : R) :
    T a = ∑ j, (m j : ℂ) * phase j a := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  apply mul_left_cancel₀ hp
  symm
  calc
    _ = ∑ b, ∑ j, phase (a - b) j * T b := by
      simp_rw [mul_sum, ← mul_assoc, ← hm, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
      have he : phase (-j) b * phase j a = phase (a - b) j := by
        simp only [phase, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [mul_right_comm, he]
    _ = _ := by
      simp_rw [← sum_mul, sum_phase, sub_eq_zero, ite_mul, zero_mul]
      simp

variable {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [Fintype K]

/-- The character of a power of `x` on the space fixed by `K`, computed by averaging. -/
noncomputable def averageColumn (x : G) (χ : Irr G) (a : R) : ℂ :=
  (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (x ^ a.val * k.val)

private theorem exists_average_frequency (x : G) (hx : orderOf x = p)
    (hc : ∀ k : K, Commute x k.val) (χ : Irr G) (j : R) :
    ∃ m : ℕ, ∑ a, phase (-j) a * averageColumn K x χ a = (p : ℂ) * m := by
  classical
  obtain ⟨N, hN, hχ⟩ := χ.exists_simple'
  let ρ := Representation.ofModule' (k := ℂ) (G := G) N
  let D := Multiplicative R × K
  let u : D →* G := {
    toFun := fun z => x ^ z.1.toAdd.val * z.2.val
    map_one' := by simp
    map_mul' := by
      rintro ⟨a, k⟩ ⟨b, l⟩
      change x ^ (a.toAdd + b.toAdd).val * (k.val * l.val) =
        x ^ a.toAdd.val * k.val * (x ^ b.toAdd.val * l.val)
      have hpow (n : ℕ) : x ^ (n % p) = x ^ n := by rw [← hx, pow_mod_orderOf]
      rw [ZMod.val_add, hpow, pow_add, mul_assoc, mul_assoc,
        ((hc k).pow_left b.toAdd.val).left_comm] }
  let σ : Representation ℂ D N := {
    toFun := fun z => phase (-j) z.1.toAdd • ρ (u z)
    map_one' := by simp
    map_mul' := by
      intro z w
      change phase (-j) (z.1.toAdd + w.1.toAdd) • ρ (u (z * w)) =
        (phase (-j) z.1.toAdd • ρ (u z)) * (phase (-j) w.1.toAdd • ρ (u w))
      rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
      simp [phase, mul_add, AddChar.map_add_eq_mul] }
  have hρ (g : G) : trace ℂ N (ρ g) = χ g := by
    have h := congrArg (fun φ : ClassFunction G => φ g) hχ.symm
    simpa [ρ, MonoidAlgebra.moduleCharacter_apply, MonoidAlgebra.ofModule'_eq_actionEnd] using h
  have hσ (a : Multiplicative R) (k : K) :
      σ.character (a, k) = phase (-j) a.toAdd * χ (x ^ a.toAdd.val * k.val) := by
    change trace ℂ N (phase (-j) a.toAdd • ρ (x ^ a.toAdd.val * k.val)) = _
    rw [map_smul, smul_eq_mul, hρ]
  let : Invertible (Nat.card D : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨Module.finrank ℂ σ.invariants, ?_⟩
  have hcard : Nat.card D = p * Nat.card K := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [← σ.card_inv_mul_sum_char_eq_finrank, hcard, Nat.cast_mul, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (Multiplicative.toAdd : Multiplicative R ≃ R)]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [← mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp, one_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [averageColumn, hσ, ← mul_sum]
  ring

/-- Every averaged restriction is a nonnegative integral combination of
the linear characters of the cyclic group. -/
theorem exists_average_expansion (x : G) (hx : orderOf x = p)
    (hc : ∀ k : K, Commute x k.val) (χ : Irr G) :
    ∃ m : R → ℕ, ∀ a, averageColumn K x χ a = ∑ j, (m j : ℂ) * phase j a := by
  choose m hm using exists_average_frequency K x hx hc χ
  exact ⟨m, expand_fourier _ m hm⟩

end Erdos1160.CharacterRows
