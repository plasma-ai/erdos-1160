module

public import Erdos1160.BinaryTernaryInverterSplit
public import Erdos1160.HigmanClassTwoEffective
import all Erdos1160.BinaryFixedFreeInverters
import all Erdos1160.BinaryTernaryMovingDimensions
import Mathlib.FieldTheory.Finiteness

/-!
# Uniform dimension and inverter bounds for binary rotations

A fixed-point-free rotation of cube one has an even-dimensional space.
An involutive inverter is determined by a subspace of half that dimension.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- A finite binary vector space carrying a fixed-point-free rotation
of cube one has even dimension. -/
theorem binary_fixed_free_finrank_even (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfree : ∀ x, a x = x → x = 0) : Even (Module.finrank (ZMod 2) V) := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let n := Module.finrank (ZMod 2) V
  have hmod := binary_card_mod_three_of_fixed_free a ha hfree
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hmod
  change (2 : ℕ) ^ n ≡ 1 [MOD 3] at hmod
  obtain he | ho : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  · exact ⟨n / 2, by omega⟩
  · rw [ho, pow_succ, pow_mul] at hmod
    have hodd : ((2 : ℕ) ^ 2) ^ (n / 2) * 2 ≡ 2 [MOD 3] := by
      have hsquare : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
      simpa only [one_pow, one_mul] using (hsquare.pow (n / 2)).mul_right 2
    exact ((by decide : ¬ (1 : ℕ) ≡ 2 [MOD 3]) (hmod.symm.trans hodd)).elim

/-- A nontrivial binary rotation of cube one has positive even moving dimension. -/
theorem moving_finrank_eq_two_mul (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hne : a ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ Module.finrank (ZMod 2) (ternaryMoving a) = 2 * k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  obtain ⟨k, hk⟩ := binary_fixed_free_finrank_even (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  have hm : Module.finrank (ZMod 2) (ternaryMoving a) ≠ 0 := by
    intro hzero
    have hM := Submodule.finrank_eq_zero.mp hzero
    have hF : ternaryFixed a = ⊤ := by
      simpa only [hM, sup_bot_eq] using (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  exact ⟨k, by omega, by omega⟩

/-- The Gaussian count bounds the involutive inverters of a fixed-point-free
binary rotation in any even dimension. -/
theorem card_binary_inverters_le_gaussProduct {a : V ≃ₗ[ZMod 2] V} (ha : a ^ 3 = 1)
    (hfree : ∀ x, a x = x → x = 0) {k : ℕ} (hm : Module.finrank (ZMod 2) V = 2 * k) :
    Nat.card (BinaryInverters a) ≤ Higman.gaussProduct (2 * k) k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun F : Submodule (ZMod 2) V => (F : Set V)) SetLike.coe_injective
  let code (b : BinaryInverters a) : Higman.DimSubspace V k :=
    ⟨inverterFixedSpace b.val, by
      have hr := inverterFixedSpace_finrank ha hfree b
      omega⟩
  calc
    _ ≤ Nat.card (Higman.DimSubspace V k) :=
      Nat.card_le_card_of_injective code (fun _ _ h =>
        inverterFixedSpace_injective ha hfree (congrArg Subtype.val h))
    _ = _ := by rw [Higman.card_dimSubspace_eq_gaussCard, hm, Higman.gaussProduct_eq_gaussCard]

end Erdos1160

/-- info: 'Erdos1160.moving_finrank_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.moving_finrank_eq_two_mul

/-- info: 'Erdos1160.card_binary_inverters_le_gaussProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_gaussProduct
