module

public import Erdos1160.ExponentTwoLayerBranching
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Square-zero endomorphisms of prescribed rank over the binary field

A square-zero map of rank `r` is determined by its kernel and its induced
map from the `r`-dimensional quotient to that kernel.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- The rank-`r` square-zero endomorphisms number at most
`4 * 2 ^ (2 * (r * (d - r)))`, where `d` is the dimension. -/
theorem card_binary_square_zero_rank_le (r : ℕ) :
    Nat.card {f : V →ₗ[ZMod 2] V //
      f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r} ≤
        4 * 2 ^ (2 * (r * (Module.finrank (ZMod 2) V - r))) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let C := {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ W) = r}
  let A := {f : V →ₗ[ZMod 2] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r}
  let D := Σ W : C, (V ⧸ W.val) →ₗ[ZMod 2] W.val
  let code (f : A) : D :=
    ⟨⟨f.val.ker, f.val.quotKerEquivRange.finrank_eq.trans f.property.2⟩,
      (Submodule.inclusion (LinearMap.range_le_ker_iff.mpr f.property.1)).comp
        f.val.quotKerEquivRange.toLinearMap⟩
  have hcode : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simpa only [code, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
      Submodule.mkQ_apply, LinearMap.quotKerEquivRange_apply_mk] using
      congrArg (fun a : D => ((a.2 (a.1.val.mkQ x)).val : V)) h
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let (W : C) : Finite ((V ⧸ W.val) →ₗ[ZMod 2] W.val) := by
    let : Finite (V ⧸ W.val) := Finite.of_surjective W.val.mkQ W.val.mkQ_surjective
    exact Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype C := Fintype.ofFinite _
  have hcard (W : C) :
      Nat.card ((V ⧸ W.val) →ₗ[ZMod 2] W.val) =
        2 ^ (r * (Module.finrank (ZMod 2) V - r)) := by
    have h := W.val.finrank_quotient_add_finrank
    rw [W.property] at h
    have hw : Module.finrank (ZMod 2) W.val = Module.finrank (ZMod 2) V - r := by omega
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Module.finrank_linearMap,
      W.property, hw]
  calc
    Nat.card A ≤ Nat.card D := Nat.card_le_card_of_injective code hcode
    _ = Nat.card C * 2 ^ (r * (Module.finrank (ZMod 2) V - r)) := by
      rw [show D = (Σ W : C, (V ⧸ W.val) →ₗ[ZMod 2] W.val) from rfl, Nat.card_sigma]
      simp only [hcard, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
    _ ≤ (4 * 2 ^ (r * (Module.finrank (ZMod 2) V - r))) *
        2 ^ (r * (Module.finrank (ZMod 2) V - r)) :=
      Nat.mul_le_mul_right _ (card_binaryCodimension_le_four_mul_pow r)
    _ = _ := by rw [mul_assoc, ← pow_add, ← two_mul]

omit [Finite V] in
private theorem binary_add_self (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- A linear involution over the binary field gives a square-zero map by
adding the identity. The same rank bound therefore counts the involutions. -/
theorem card_binary_involutive_linear_equiv_rank_le (r : ℕ) :
    Nat.card {e : V ≃ₗ[ZMod 2] V // Function.Involutive e ∧
        Module.finrank (ZMod 2) (e.toLinearMap + LinearMap.id).range = r} ≤
        4 * 2 ^ (2 * (r * (Module.finrank (ZMod 2) V - r))) := by
  let A := {e : V ≃ₗ[ZMod 2] V // Function.Involutive e ∧
    Module.finrank (ZMod 2) (e.toLinearMap + LinearMap.id).range = r}
  let D := {f : V →ₗ[ZMod 2] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r}
  let code (e : A) : D := ⟨e.val.toLinearMap + LinearMap.id, by
    refine ⟨?_, e.property.2⟩
    ext x
    change e.val (e.val x + x) + (e.val x + x) = 0
    rw [map_add, e.property.1 x]
    calc
      (x + e.val x) + (e.val x + x) = (x + x) + (e.val x + e.val x) := by ac_rfl
      _ = 0 := by rw [binary_add_self x, binary_add_self (e.val x), zero_add]⟩
  have hcode : Function.Injective code := by
    intro e e' h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact add_right_cancel (congrArg (fun f : D => f.val x) h)
  let : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective code hcode).trans (card_binary_square_zero_rank_le r)

/-- The rank of an equivalence plus the identity determines the cardinality of
its fixed space over the binary field. -/
theorem card_binary_fixedBy_linear_equiv (e : V ≃ₗ[ZMod 2] V) :
    Nat.card {x : V // e x = x} =
      2 ^ (Module.finrank (ZMod 2) V -
        Module.finrank (ZMod 2) (e.toLinearMap + LinearMap.id).range) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let f := e.toLinearMap + LinearMap.id
  let eqv : {x : V // e x = x} ≃ f.ker := Equiv.subtypeEquivRight fun x => by
    change e x = x ↔ e x + x = 0
    constructor
    · intro h
      rw [h, binary_add_self]
    · intro h
      apply add_right_cancel (b := x)
      rw [h, binary_add_self]
  rw [Nat.card_congr eqv, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have h := f.finrank_range_add_finrank_ker
  have hker : Module.finrank (ZMod 2) f.ker =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) f.range := by omega
  rw [hker]

end Erdos1160

/-- info: 'Erdos1160.card_binary_involutive_linear_equiv_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_involutive_linear_equiv_rank_le

/-- info: 'Erdos1160.card_binary_fixedBy_linear_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_fixedBy_linear_equiv
