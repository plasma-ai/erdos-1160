module

public import Erdos1160.PairedPrimeTraceRestriction
import all Erdos1160.External.Burnside.Burnside
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Character values on a conjugate coset of a cyclic subgroup
-/

@[expose] public section

open Finset LinearMap

namespace Erdos1160

/-- The character of an involution is the difference of its two eigenvalue multiplicities. -/
theorem exists_int_character_of_involution {G : Type*} [Group G] [Fintype G]
    (χ : Irr G) (t : G) (ht : orderOf t = 2) : ∃ b : ℤ, χ t = (b : ℂ) := by
  obtain ⟨m, hm, _⟩ := Irr.exists_eq_sum_zeta_pow_mul_natCast χ t
    (ht.symm ▸ (IsPrimitiveRoot.neg_one 0 (by decide) : IsPrimitiveRoot (-1 : ℂ) 2))
  refine ⟨(m 0 : ℤ) - m 1, ?_⟩
  rw [ht, sum_range_succ, sum_range_succ] at hm
  simpa [sub_eq_add_neg] using hm

private theorem idempotent_vanishes {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : V →ₗ[ℂ] V} (he : IsIdempotentElem e)
    (ht : trace ℂ V e = 0) : e = 0 := he.eq_zero_of_trace_eq_zero ht

/-- If all elements of t times a prime-order cyclic subgroup are conjugate to t,
then a character whose restriction has no fixed vectors vanishes at t. -/
theorem character_eq_zero_of_cyclic_coset {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G] (χ : Irr G) (x t : G) (hx : orderOf x = p)
    (hcos : ∀ a : ZMod p, IsConj t (t * x ^ a.val))
    (htr : ∑ a : ZMod p, χ (x ^ a.val) = 0) : χ t = 0 := by
  classical
  obtain ⟨N, hN, hχ⟩ := χ.exists_simple'
  have := hN
  let ρ := Representation.ofModule' (k := ℂ) (G := G) (↥N)
  have htrace (g : G) : χ g = trace ℂ (↥N) (ρ g) := by
    have e := congrArg (fun φ : ClassFunction G => φ g) hχ
    simpa [ρ, MonoidAlgebra.ofModule'_eq_actionEnd, MonoidAlgebra.moduleCharacter_apply] using e
  let u (a : ZMod p) := x ^ a.val
  have hu (a b : ZMod p) : u a * u b = u (a+b) := by
    dsimp only [u]
    rw [← pow_add, pow_eq_pow_iff_modEq, hx]
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    simp
  let A := ∑ a, ρ (u a)
  have hsum (a : ZMod p) : ∑ b : ZMod p, ρ (u (b+a)) = A := by
    exact Equiv.sum_comp (Equiv.addRight a) (fun b => ρ (u b))
  have hmul : A * A = (p : ℂ) • A := by
    change (∑ a, ρ (u a)) * (∑ b, ρ (u b)) = _
    simp only [sum_mul, mul_sum, ← map_mul, hu, hsum, sum_const, card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]
  have hzero : trace ℂ (↥N) A = 0 := by
    change trace ℂ (↥N) (∑ a, ρ (u a)) = 0
    simpa only [map_sum, ← htrace, u] using htr
  let e := (p : ℂ)⁻¹ • A
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hproj : IsIdempotentElem e := by
    change ((p : ℂ)⁻¹ • A) * ((p : ℂ)⁻¹ • A) = _
    rw [smul_mul_assoc, mul_smul_comm, hmul]
    simp [e, smul_smul, hp]
  have he : e = 0 := by
    exact idempotent_vanishes hproj (by simp [e, hzero])
  have hA : A = 0 := (smul_eq_zero.mp he).resolve_left (inv_ne_zero hp)
  have hs := congrArg (fun B : Module.End ℂ (↥N) => trace ℂ (↥N) (ρ t * B)) hA
  have heval (a : ZMod p) : χ (t * u a) = χ t := (χ.toClassFunction.apply_eq_of_isConj (hcos a)).symm
  simp only [A, mul_sum, ← map_mul, map_sum, ← htrace, heval, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, mul_zero, map_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left hp

end Erdos1160
