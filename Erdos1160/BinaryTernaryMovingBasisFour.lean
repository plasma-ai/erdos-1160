module

public import Erdos1160.BinaryTernaryInverterSplit
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import all Erdos1160.BinaryTernaryInvariantPlanes

/-!
# An orbit basis for a four-dimensional moving space

Two seeds and their first images span the moving space. The second image
of each seed is the sum of the first two vectors.
-/

@[expose] public section

namespace Erdos1160

/-- In dimension four, the moving space has a basis given by two consecutive
vectors from each of two rotation orbits. -/
theorem exists_ternaryMovingRotation_basis_fin_four
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hd : Module.finrank (ZMod 2) (ternaryMoving a) = 4) :
    ∃ b : Module.Basis (Fin 4) (ZMod 2) (ternaryMoving a),
      ternaryMovingRotation a ha (b 0) = b 1 ∧ ternaryMovingRotation a ha (b 2) = b 3 := by
  let M := ternaryMoving a
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  let r := ternaryMovingRotation a ha
  have hr : r ^ 3 = 1 := ternaryMovingRotation_cube a ha
  have hfree : ∀ x : M, r x = x → x = 0 := ternaryMovingRotation_free a ha
  obtain ⟨s, hs⟩ := exists_binary_ternary_orbit_seeds_span r hr hfree
    (Or.inr rfl : (2 : ℕ) = 1 ∨ 2 = 2) (show Module.finrank (ZMod 2) M = 2 * 2 from hd)
  let v : Fin 4 → M := ![s 0, r (s 0), s 1, r (s 1)]
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hseed (i : Fin 2) : s i ∈ W := by
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
  have himage (i : Fin 2) : r (s i) ∈ W := by
    fin_cases i
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
  have hpow (n : ℕ) : r ^ n = r ^ (n % 3) := by
    calc
      _ = r ^ (n % 3 + 3 * (n / 3)) := congrArg (fun k : ℕ => r ^ k) (Nat.mod_add_div n 3).symm
      _ = _ := by rw [pow_add, pow_mul, hr, one_pow, mul_one]
  have hW : ⊤ ≤ W := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, n⟩, rfl⟩
    change (r ^ n) (s i) ∈ W
    rw [hpow]
    have hn : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases k : n % 3
    · simpa using hseed i
    · simpa using himage i
    · rw [pow_two, LinearEquiv.mul_apply, rotation_square_eq_add r hr hfree]
      exact W.add_mem (hseed i) (himage i)
  have hl := linearIndependent_of_top_le_span_of_card_eq_finrank hW
    (by simpa only [Fintype.card_fin] using hd.symm)
  let b : Module.Basis (Fin 4) (ZMod 2) M := Module.Basis.mk hl hW
  have hb (i : Fin 4) : b i = v i := Module.Basis.mk_apply hl hW i
  refine ⟨b, ?_, ?_⟩
  · rw [hb, hb]
    rfl
  · rw [hb, hb]
    rfl

end Erdos1160

/-- info: 'Erdos1160.exists_ternaryMovingRotation_basis_fin_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_ternaryMovingRotation_basis_fin_four
