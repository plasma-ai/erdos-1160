module

public import Erdos1160.BinaryInvolutionSum
import all Erdos1160.BinaryInvolutionSum
import all Erdos1160.BinarySquareZeroCount

/-!
# Binary involutions with a marked fixed vector

For a reflection lift the square is fixed by the reflection as well as
the rotation. An involution whose difference from the identity has rank
`r` allows only `2 ^ (d - r)` fixed vectors in dimension `d`.
-/

@[expose] public section

namespace Erdos1160

open Higman

def binaryFixedSum (d : ℕ) : ℕ :=
  ∑ r : Fin (d / 2 + 1),
    (gaussProduct d (d - r.val) * ∏ i : Fin r.val, (2 ^ (d - r.val) - 2 ^ i.val)) *
      2 ^ (d - r.val)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

theorem card_binary_involution_fixed_le :
    Nat.card {p : (V ≃ₗ[ZMod 2] V) × V // Function.Involutive p.1 ∧ p.1 p.2 = p.2} ≤
      binaryFixedSum (Module.finrank (ZMod 2) V) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let d := Module.finrank (ZMod 2) V
  let A := {p : (V ≃ₗ[ZMod 2] V) × V // Function.Involutive p.1 ∧ p.1 p.2 = p.2}
  let C (r : Fin (d / 2 + 1)) :=
    {f : V →ₗ[ZMod 2] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r.val}
  let f (p : A) := p.val.1.toLinearMap + LinearMap.id
  have hs (p : A) : (f p).comp (f p) = 0 := by
    ext x
    change p.val.1 (p.val.1 x + x) + (p.val.1 x + x) = 0
    rw [map_add, p.property.1 x]
    calc
      (x + p.val.1 x) + (p.val.1 x + x) = (x + x) + (p.val.1 x + p.val.1 x) := by ac_rfl
      _ = 0 := by rw [binary_add_self x, binary_add_self (p.val.1 x), zero_add]
  have hr (p : A) : Module.finrank (ZMod 2) (f p).range ≤ d / 2 := by
    have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (hs p))
    have hadd := (f p).finrank_range_add_finrank_ker
    unfold d
    omega
  let D := Σ r, Σ g : C r, g.val.ker
  let code (p : A) : D :=
    ⟨⟨_, Nat.lt_succ_of_le (hr p)⟩, ⟨f p, hs p, rfl⟩, ⟨p.val.2, by
      change p.val.1 p.val.2 + p.val.2 = 0
      rw [p.property.2, binary_add_self]⟩⟩
  have hinj : Function.Injective code := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · apply LinearEquiv.ext
      intro x
      exact add_right_cancel (congrArg (fun z : D => z.2.1.val x) h)
    · exact congrArg (fun z : D => z.2.2.val) h
  apply (Nat.card_le_card_of_injective code hinj).trans
  unfold D binaryFixedSum
  rw [Nat.card_sigma]
  apply Finset.sum_le_sum
  intro r _
  let : Fintype (C r) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hk (g : C r) : Nat.card g.val.ker = 2 ^ (d - r.val) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    have h := g.val.finrank_range_add_finrank_ker
    rw [g.property.2] at h
    congr 1
    unfold d
    omega
  simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _
    (card_binary_square_zero_rank_le_gauss r.val (by have := r.isLt; omega))

end Erdos1160

/-- info: 'Erdos1160.card_binary_involution_fixed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_involution_fixed_le
