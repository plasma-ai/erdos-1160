module

public import Erdos1160.BinarySquareZeroCount
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary linear actions of order dividing four

For a map whose fourth power is zero, its restriction to the kernel of
its square and its induced map on the quotient are square-zero. Two
lifts of the resulting pair differ by a map from the quotient to the kernel.
-/

@[expose] public section

namespace Erdos1160

open Finset

local instance binaryFourthPowerCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance {U W : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W] : Finite (U →ₗ[ZMod 2] W) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private abbrev BinarySquareZero (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  {f : V →ₗ[ZMod 2] V // f.comp f = 0}

private theorem card_binary_square_zero_le (V : Type*) [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] :
    Nat.card (BinarySquareZero V) ≤
      4 * (Module.finrank (ZMod 2) V + 1) * 2 ^ (Module.finrank (ZMod 2) V ^ 2 / 2) := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let d := Module.finrank (ZMod 2) V
  let C (r : Fin (d + 1)) := {f : V →ₗ[ZMod 2] V //
    f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r.val}
  let code (f : BinarySquareZero V) : Σ r, C r := by
    let r := Module.finrank (ZMod 2) f.val.range
    exact ⟨⟨r, Nat.lt_succ_of_le (Submodule.finrank_le _)⟩, ⟨f.val, f.property, rfl⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    exact Subtype.ext (congrArg (fun c : Σ r, C r => c.2.val) h)
  have hcount (r : Fin (d + 1)) : Nat.card (C r) ≤ 4 * 2 ^ (d ^ 2 / 2) := by
    let k := d - r.val
    have hd : r.val + k = d := Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)
    have hsq : 4 * (r.val * k) ≤ (r.val + k) ^ 2 := by
      exact_mod_cast (show (4 : ℤ) * ((r.val : ℤ) * k) ≤ ((r.val : ℤ) + k) ^ 2 by
        nlinarith only [sq_nonneg ((r.val : ℤ) - k)])
    rw [hd] at hsq
    have he : 2 * (r.val * k) ≤ d ^ 2 / 2 := by omega
    exact (card_binary_square_zero_rank_le r.val).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
  calc
    _ ≤ Nat.card (Σ r, C r) := Nat.card_le_card_of_injective code hinj
    _ = ∑ r, Nat.card (C r) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (d + 1), 4 * 2 ^ (d ^ 2 / 2) := sum_le_sum fun r _ => hcount r
    _ = _ := by
      simp only [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin]
      change (d + 1) * (4 * 2 ^ (d ^ 2 / 2)) = 4 * (d + 1) * 2 ^ (d ^ 2 / 2)
      ac_rfl

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem card_fourth_power_zero_of_ker_square_le (K : Submodule (ZMod 2) V) :
    Nat.card {f : V →ₗ[ZMod 2] V // f ^ 4 = 0 ∧ (f ^ 2).ker = K} ≤
      (Nat.card (BinarySquareZero K) * Nat.card (BinarySquareZero (V ⧸ K))) *
        Nat.card ((V ⧸ K) →ₗ[ZMod 2] K) := by
  let : Finite (V ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  let A := {f : V →ₗ[ZMod 2] V // f ^ 4 = 0 ∧ (f ^ 2).ker = K}
  let D := BinarySquareZero K × BinarySquareZero (V ⧸ K)
  have hzero (f : A) {x : V} (hx : x ∈ K) : f.val (f.val x) = 0 := by
    rw [← f.property.2, LinearMap.mem_ker] at hx
    simpa only [pow_two, Module.End.mul_apply] using hx
  have hstable (f : A) : ∀ x ∈ K, f.val x ∈ K := by
    intro x hx
    have h : f.val x ∈ (f.val ^ 2).ker := by
      rw [LinearMap.mem_ker]
      change (f.val * f.val) (f.val x) = 0
      rw [Module.End.mul_apply, hzero f hx, map_zero]
    simpa only [f.property.2] using h
  let restrict (f : A) : BinarySquareZero K :=
    ⟨f.val.restrict (hstable f), by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact hzero f x.property⟩
  let quotient (f : A) : BinarySquareZero (V ⧸ K) :=
    ⟨K.mapQ K f.val (hstable f), by
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := K.mkQ_surjective z
      change K.mkQ (f.val (f.val x)) = 0
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      have hf : f.val ^ 2 * f.val ^ 2 = 0 := by
        rw [← pow_add]
        exact f.property.1
      have h : f.val (f.val x) ∈ (f.val ^ 2).ker := by
        rw [LinearMap.mem_ker]
        exact DFunLike.congr_fun hf x
      simpa only [f.property.2] using h⟩
  let data (f : A) : D := (restrict f, quotient f)
  let I := Set.range data
  let key (f : A) : I := ⟨data f, f, rfl⟩
  let rep (c : I) := c.property.choose
  have hrep (f : A) : data (rep (key f)) = data f := (key f).property.choose_spec
  have hinto (f : A) (x : V) : (f.val - (rep (key f)).val) x ∈ K := by
    have h := congrArg (fun c : D => c.2.val (K.mkQ x)) (hrep f)
    change K.mkQ ((rep (key f)).val x) = K.mkQ (f.val x) at h
    have hx : (f.val - (rep (key f)).val) x ∈ K.mkQ.ker := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, h, sub_self]
    simpa only [Submodule.ker_mkQ] using hx
  let diff (f : A) : (V ⧸ K) →ₗ[ZMod 2] K :=
    K.liftQ ((f.val - (rep (key f)).val).codRestrict K (hinto f)) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change f.val x - (rep (key f)).val x = 0
      have h := congrArg (fun c : D => (c.1.val ⟨x, hx⟩).val) (hrep f)
      change (rep (key f)).val x = f.val x at h
      rw [h, sub_self])
  let code (f : A) : I × ((V ⧸ K) →ₗ[ZMod 2] K) := (key f, diff f)
  have hinj : Function.Injective code := by
    intro f g h
    have hkey : key f = key g := congrArg Prod.fst h
    apply Subtype.ext
    ext x
    have hd := congrArg (fun c : I × ((V ⧸ K) →ₗ[ZMod 2] K) => (c.2 (K.mkQ x)).val) h
    change f.val x - (rep (key f)).val x = g.val x - (rep (key g)).val x at hd
    rw [← hkey] at hd
    exact sub_left_inj.mp hd
  calc
    Nat.card A ≤ Nat.card (I × ((V ⧸ K) →ₗ[ZMod 2] K)) :=
      Nat.card_le_card_of_injective code hinj
    _ = Nat.card I * Nat.card ((V ⧸ K) →ₗ[ZMod 2] K) := Nat.card_prod _ _
    _ ≤ Nat.card D * Nat.card ((V ⧸ K) →ₗ[ZMod 2] K) :=
      Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    _ = _ := by rw [show D = (BinarySquareZero K × BinarySquareZero (V ⧸ K)) from rfl, Nat.card_prod]

private theorem quarter_block_exponent_le (s r : ℕ) :
    2 * (s * r) + s ^ 2 / 2 + r ^ 2 / 2 ≤ 3 * (s + r) ^ 2 / 4 := by
  have hs : 8 * (s * r) + 2 * s ^ 2 + 2 * r ^ 2 ≤ 3 * (s + r) ^ 2 := by
    exact_mod_cast (show (8 : ℤ) * ((s : ℤ) * r) + 2 * (s : ℤ) ^ 2 + 2 * (r : ℤ) ^ 2 ≤
      3 * ((s : ℤ) + r) ^ 2 by nlinarith only [sq_nonneg ((s : ℤ) - r)])
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  omega

/-- The number of fourth-power-zero maps over the binary field is at most
`64 * (d + 1) ^ 3 * 2 ^ (3 * d ^ 2 / 4)`, where `d` is the dimension. -/
theorem card_binary_fourth_power_zero_le :
    Nat.card {f : V →ₗ[ZMod 2] V // f ^ 4 = 0} ≤
      64 * (Module.finrank (ZMod 2) V + 1) ^ 3 *
        2 ^ (3 * Module.finrank (ZMod 2) V ^ 2 / 4) := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let d := Module.finrank (ZMod 2) V
  let A := {f : V →ₗ[ZMod 2] V // f ^ 4 = 0}
  let C (r : Fin (d + 1)) := {K : Submodule (ZMod 2) V //
    Module.finrank (ZMod 2) (V ⧸ K) = r.val}
  let F {r : Fin (d + 1)} (K : C r) :=
    {f : V →ₗ[ZMod 2] V // f ^ 4 = 0 ∧ (f ^ 2).ker = K.val}
  let code (f : A) : Σ r, Σ K : C r, F K := by
    let K := (f.val ^ 2).ker
    let r := Module.finrank (ZMod 2) (V ⧸ K)
    have hr : r ≤ d := LinearMap.finrank_le_finrank_of_surjective K.mkQ_surjective
    exact ⟨⟨r, Nat.lt_succ_of_le hr⟩, ⟨⟨K, rfl⟩, ⟨f.val, f.property, rfl⟩⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    exact Subtype.ext (congrArg (fun c : Σ r, Σ K : C r, F K => c.2.2.val) h)
  have hcount (r : Fin (d + 1)) :
      Nat.card (Σ K : C r, F K) ≤ 64 * (d + 1) ^ 2 * 2 ^ (3 * d ^ 2 / 4) := by
    let s := d - r.val
    have hsr : s + r.val = d := Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
    let : Fintype (C r) := Fintype.ofFinite _
    have hF (K : C r) :
        Nat.card (F K) ≤ 16 * ((s + 1) * (r.val + 1)) *
          2 ^ (s ^ 2 / 2 + r.val ^ 2 / 2 + r.val * s) := by
      let : Finite (V ⧸ K.val) := Finite.of_surjective K.val.mkQ K.val.mkQ_surjective
      have hk := K.val.finrank_quotient_add_finrank
      rw [K.property] at hk
      have hs : Module.finrank (ZMod 2) K.val = s := by
        change r.val + Module.finrank (ZMod 2) K.val = d at hk
        omega
      have hhom : Nat.card ((V ⧸ K.val) →ₗ[ZMod 2] K.val) = 2 ^ (r.val * s) := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Module.finrank_linearMap,
          K.property, hs]
      have h₁ := card_binary_square_zero_le K.val
      have h₂ := card_binary_square_zero_le (V ⧸ K.val)
      rw [hs] at h₁
      rw [K.property] at h₂
      calc
        Nat.card (F K) ≤ (Nat.card (BinarySquareZero K.val) *
            Nat.card (BinarySquareZero (V ⧸ K.val))) *
            Nat.card ((V ⧸ K.val) →ₗ[ZMod 2] K.val) :=
          card_fourth_power_zero_of_ker_square_le K.val
        _ ≤ ((4 * (s + 1) * 2 ^ (s ^ 2 / 2)) *
            (4 * (r.val + 1) * 2 ^ (r.val ^ 2 / 2))) * 2 ^ (r.val * s) := by
          rw [hhom]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
        _ = _ := by simp only [pow_add]; ring
    have hexp : r.val * s + (s ^ 2 / 2 + r.val ^ 2 / 2 + r.val * s) ≤ 3 * d ^ 2 / 4 := by
      have h := quarter_block_exponent_le s r.val
      rw [hsr, mul_comm s r.val] at h
      omega
    have hsize : (s + 1) * (r.val + 1) ≤ (d + 1) ^ 2 :=
      (Nat.mul_le_mul (by omega) (by omega)).trans_eq (pow_two (d + 1)).symm
    calc
      Nat.card (Σ K : C r, F K) = ∑ K, Nat.card (F K) := Nat.card_sigma
      _ ≤ ∑ _ : C r, 16 * ((s + 1) * (r.val + 1)) *
          2 ^ (s ^ 2 / 2 + r.val ^ 2 / 2 + r.val * s) := sum_le_sum fun K _ => hF K
      _ = Nat.card (C r) * (16 * ((s + 1) * (r.val + 1)) *
          2 ^ (s ^ 2 / 2 + r.val ^ 2 / 2 + r.val * s)) := by
        simp only [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
      _ ≤ (4 * 2 ^ (r.val * s)) * (16 * ((s + 1) * (r.val + 1)) *
          2 ^ (s ^ 2 / 2 + r.val ^ 2 / 2 + r.val * s)) :=
        Nat.mul_le_mul_right _ (card_binaryCodimension_le_four_mul_pow r.val)
      _ = 64 * ((s + 1) * (r.val + 1)) *
          2 ^ (r.val * s + (s ^ 2 / 2 + r.val ^ 2 / 2 + r.val * s)) := by
        rw [pow_add (2 : ℕ) (r.val * s)]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsize) (Nat.pow_le_pow_right (by decide) hexp)
  calc
    Nat.card A ≤ Nat.card (Σ r, Σ K : C r, F K) := Nat.card_le_card_of_injective code hinj
    _ = ∑ r, Nat.card (Σ K : C r, F K) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (d + 1), 64 * (d + 1) ^ 2 * 2 ^ (3 * d ^ 2 / 4) :=
      sum_le_sum fun r _ => hcount r
    _ = _ := by
      simp only [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin]
      change (d + 1) * (64 * (d + 1) ^ 2 * 2 ^ (3 * d ^ 2 / 4)) =
        64 * (d + 1) ^ 3 * 2 ^ (3 * d ^ 2 / 4)
      ring

omit [Finite V] in
private theorem binary_end_add_self (f : V →ₗ[ZMod 2] V) : f + f = 0 := by
  ext x
  change f x + f x = 0
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

omit [Finite V] in
private theorem binary_end_add_one_sq (f : V →ₗ[ZMod 2] V) : (f + 1) ^ 2 = f ^ 2 + 1 := by
  rw [pow_two (f + 1), pow_two f, add_mul, mul_add, mul_add]
  simp only [mul_one, one_mul]
  rw [add_assoc, ← add_assoc f f 1, binary_end_add_self, zero_add]

/-- Binary linear equivalences of order dividing four satisfy the corresponding
fourth-power-zero count after adding the identity. -/
theorem card_binary_linear_equiv_pow_four_eq_one_le :
    Nat.card {e : V ≃ₗ[ZMod 2] V // e ^ 4 = 1} ≤
      64 * (Module.finrank (ZMod 2) V + 1) ^ 3 *
        2 ^ (3 * Module.finrank (ZMod 2) V ^ 2 / 4) := by
  let A := {e : V ≃ₗ[ZMod 2] V // e ^ 4 = 1}
  let B := {f : V →ₗ[ZMod 2] V // f ^ 4 = 0}
  let code (e : A) : B := ⟨e.val.toLinearMap + 1, by
    have ha : e.val.toLinearMap ^ 4 = 1 := by
      let f : (V ≃ₗ[ZMod 2] V) →* (V →ₗ[ZMod 2] V) :=
        LinearEquiv.automorphismGroup.toLinearMapMonoidHom
      change f e.val ^ 4 = 1
      rw [← map_pow, e.property, map_one]
    calc
      _ = ((e.val.toLinearMap + 1) ^ 2) ^ 2 := pow_mul _ 2 2
      _ = 0 := by rw [binary_end_add_one_sq, binary_end_add_one_sq, ← pow_mul, ha,
        binary_end_add_self]⟩
  have hinj : Function.Injective code := by
    intro e e' h
    apply Subtype.ext
    ext x
    exact add_right_cancel (congrArg (fun f : B => f.val x) h)
  exact (Nat.card_le_card_of_injective code hinj).trans card_binary_fourth_power_zero_le

end Erdos1160

/-- info: 'Erdos1160.card_binary_linear_equiv_pow_four_eq_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_linear_equiv_pow_four_eq_one_le
