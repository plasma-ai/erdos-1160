module

public import Erdos1160.BinaryTernaryInverterBounds
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup

/-!
# The moving dimensions of small binary rotations

An order-three rotation has only the zero vector fixed on its moving
part. The orbit count modulo three forces its moving dimension to be even.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem binary_card_mod_three_of_fixed_free (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfix : ∀ x : V, a x = x → x = 0) :
    Nat.card V ≡ 1 [MOD 3] := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun e : V ≃ₗ[ZMod 2] V => (e : V → V)) DFunLike.coe_injective
  let R := Subgroup.zpowers a
  have hR : IsPGroup 3 R := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one ha)
  let z : MulAction.fixedPoints R V := ⟨0, fun b => map_zero (b : V ≃ₗ[ZMod 2] V)⟩
  let : Unique (MulAction.fixedPoints R V) :=
    { default := z
      uniq := fun x => Subtype.ext (hfix x.val (x.property ⟨a, Subgroup.mem_zpowers a⟩)) }
  have hcard : Nat.card (MulAction.fixedPoints R V) = 1 := Nat.card_unique
  simpa only [hcard] using hR.card_modEq_card_fixedPoints V

/-- A nontrivial binary rotation in dimension at most five has moving dimension
two or four. -/
theorem ternary_moving_finrank_eq_two_or_four (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hne : a ≠ 1) (hV : Module.finrank (ZMod 2) V ≤ 5) :
    Module.finrank (ZMod 2) (ternaryMoving a) = 2 ∨
      Module.finrank (ZMod 2) (ternaryMoving a) = 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let W := ternaryMoving a
  let m := Module.finrank (ZMod 2) W
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  have hpow : Nat.card W = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  change Nat.card W % 3 = 1 at hmod
  rw [hpow] at hmod
  have hm₀ : m ≠ 0 := by
    intro hm
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hm
    have hF : ternaryFixed a = ⊤ := by
      simpa only [show ternaryMoving a = ⊥ from hW, sup_bot_eq] using
        (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  have hmle : m ≤ 5 := (Submodule.finrank_le W).trans hV
  have harith : ∀ j : Fin 6, 2 ^ j.val % 3 = 1 → j.val = 0 ∨ j.val = 2 ∨ j.val = 4 := by
    decide +kernel
  exact (harith ⟨m, by omega⟩ hmod).resolve_left hm₀

/-- A nontrivial rotation of cube one in dimension at most five has at most
thirty inverters if its fixed dimension is at most one. -/
theorem card_binary_inverters_le_thirty_of_finrank_le_five (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hne : a ≠ 1) (hV : Module.finrank (ZMod 2) V ≤ 5)
    (hfixed : Module.finrank (ZMod 2) (ternaryFixed a) ≤ 1) :
    Nat.card (BinaryInverters a) ≤ 30 := by
  rcases ternary_moving_finrank_eq_two_or_four a ha hne hV with htwo | hfour
  · exact (card_binary_inverters_le_three_of_moving_finrank a ha hfixed htwo).trans (by decide)
  · exact card_binary_inverters_le_thirty_of_moving_finrank a ha hfixed hfour

/-- A binary multiplicative rotation in dimension at most five with at most
two fixed vectors has at most thirty involutive inverters. -/
theorem card_binary_mulAut_inverters_le_thirty (a : MulAut (Multiplicative V))
    (ha : a ^ 3 = 1) (hne : a ≠ 1) (hV : Module.finrank (ZMod 2) V ≤ 5)
    (hfixed : Nat.card {x : Multiplicative V // a x = x} ≤ 2) :
    Nat.card {b : MulAut (Multiplicative V) // b ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 30 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let e := binaryMulAutLinearEquiv V
  let a' := e a
  have ha' : a' ^ 3 = 1 := by
    change e a ^ 3 = 1
    rw [← map_pow, ha, map_one]
  have hne' : a' ≠ 1 := by
    intro h
    exact hne (e.injective (h.trans (map_one e).symm))
  let efix : {x : Multiplicative V // a x = x} ≃ ternaryFixed a' :=
    Multiplicative.toAdd.subtypeEquiv fun x => by
      change a x = x ↔ x.toAdd ∈ ternaryFixed a'
      rw [mem_ternaryFixed_iff]
      change a x = x ↔ (a x).toAdd = x.toAdd
      exact Multiplicative.toAdd.injective.eq_iff.symm
  have hF : Module.finrank (ZMod 2) (ternaryFixed a') ≤ 1 := by
    rw [Nat.card_congr efix, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hfixed
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ Module.finrank (ZMod 2) (ternaryFixed a') by omega)
    omega
  rw [card_binary_mulAut_inverters_eq]
  exact card_binary_inverters_le_thirty_of_finrank_le_five a' ha' hne' hV hF

end Erdos1160

/-- info: 'Erdos1160.card_binary_inverters_le_thirty_of_finrank_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_thirty_of_finrank_le_five

/-- info: 'Erdos1160.card_binary_mulAut_inverters_le_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_mulAut_inverters_le_thirty
