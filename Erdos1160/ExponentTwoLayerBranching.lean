module

public import Erdos1160.ExponentTwoLayerChildren
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

private abbrev BinaryCodimension (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (r : ℕ) :=
  {S : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ S) = r}

private abbrev BinaryCoordinates (r : ℕ) := Fin r → ZMod 2

private theorem card_binaryCodimension_mul_card_linearEquiv_le {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (r : ℕ) :
    Nat.card (BinaryCodimension V r) * Nat.card (BinaryCoordinates r ≃ₗ[ZMod 2] BinaryCoordinates r) ≤
      2 ^ (r * Module.finrank (ZMod 2) V) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) V
  let coord (S : BinaryCodimension V r) : (V ⧸ S.1) ≃ₗ[ZMod 2] BinaryCoordinates r :=
    (Module.finBasisOfFinrankEq (ZMod 2) (V ⧸ S.1) S.2).equivFun
  let f (p : BinaryCodimension V r × (BinaryCoordinates r ≃ₗ[ZMod 2] BinaryCoordinates r)) :
      V →ₗ[ZMod 2] BinaryCoordinates r :=
    (p.2.toLinearMap.comp (coord p.1).toLinearMap).comp p.1.1.mkQ
  have hker (p : BinaryCodimension V r × (BinaryCoordinates r ≃ₗ[ZMod 2] BinaryCoordinates r)) :
      (f p).ker = p.1.1 := by
    ext x
    simp [f]
  have hf : Function.Injective (fun p i => f p (b i)) := by
    rintro ⟨S, e⟩ ⟨T, g⟩ h
    have hm : f (S, e) = f (T, g) := b.ext (congrFun h)
    have hST : S = T := Subtype.ext <|
      (hker (S, e)).symm.trans ((congrArg LinearMap.ker hm).trans (hker (T, g)))
    subst T
    refine Prod.ext rfl (LinearEquiv.ext fun y => ?_)
    obtain ⟨z, rfl⟩ := (coord S).surjective y
    obtain ⟨x, rfl⟩ := S.1.mkQ_surjective z
    exact LinearMap.congr_fun hm x
  simpa [Nat.card_prod, Nat.card_fun, BinaryCoordinates, Nat.card_zmod, pow_mul] using
    Nat.card_le_card_of_injective _ hf

private theorem binaryDensityTail (r : ℕ) :
    (15 / 16 : ℚ) + (1 / 2) ^ (r + 4) ≤
      ∏ i ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (i + 5)) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.prod_range_succ]
    let t := (1 / 2 : ℚ) ^ (r + 4)
    have ht₀ : 0 ≤ t := by
      dsimp [t]
      positivity
    have ht₁ : t ≤ 1 / 16 := by
      have hp : (1 / 2 : ℚ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [t]
      rw [pow_add, show (1 / 2 : ℚ) ^ 4 = 1 / 16 by norm_num]
      calc
        _ ≤ 1 * (1 / 16) := mul_le_mul_of_nonneg_right hp (by norm_num)
        _ = _ := one_mul _
    have ht : (1 / 2 : ℚ) ^ (r + 5) = t / 2 := by
      rw [pow_succ]
      change t * (1 / 2) = t / 2
      ring
    change (15 / 16 : ℚ) + (1 / 2) ^ (r + 5) ≤
      (∏ i ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (i + 5))) * (1 - (1 / 2) ^ (r + 5))
    rw [ht]
    calc
      _ ≤ (15 / 16 + t) * (1 - t / 2) := by
        nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

private theorem binaryDensity (r : ℕ) :
    (100 / 347 : ℚ) ≤ ∏ i ∈ Finset.range r, (1 - (2 : ℚ) ^ i / 2 ^ r) := by
  have h : (∏ i ∈ Finset.range r, (1 - (2 : ℚ) ^ i / 2 ^ r)) =
      ∏ i ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (i + 1)) := by
    rw [← Finset.prod_range_reflect (fun i => 1 - (2 : ℚ) ^ i / 2 ^ r) r]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp : (2 : ℚ) ^ r = 2 ^ (r - 1 - i) * 2 ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp, div_mul_eq_div_div, div_self (by positivity : (2 : ℚ) ^ (r - 1 - i) ≠ 0), one_div_pow]
  rw [h]
  by_cases hr : r < 4
  · interval_cases r <;> norm_num [Finset.prod_range_succ]
  obtain ⟨s, rfl⟩ : ∃ s, r = 4 + s := ⟨r - 4, by omega⟩
  rw [Finset.prod_range_add]
  have htail : (15 / 16 : ℚ) ≤ ∏ i ∈ Finset.range s, (1 - (1 / 2 : ℚ) ^ (4 + i + 1)) := by
    simpa only [show ∀ i : ℕ, 4 + i + 1 = i + 5 from fun i => by omega] using
      (le_add_of_nonneg_right (by positivity : 0 ≤ (1 / 2 : ℚ) ^ (s + 4))).trans
        (binaryDensityTail s)
  have hprefix : (∏ i ∈ Finset.range 4, (1 - (1 / 2 : ℚ) ^ (i + 1))) = 315 / 1024 := by
    norm_num [Finset.prod_range_succ]
  rw [hprefix]
  calc
    _ ≤ (315 / 1024 : ℚ) * (15 / 16) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (by norm_num)

private theorem hundred_mul_pow_square_le (r : ℕ) :
    100 * 2 ^ (r * r) ≤ 347 * Nat.card (BinaryCoordinates r ≃ₗ[ZMod 2] BinaryCoordinates r) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := ZMod 2)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (BinaryCoordinates r))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]
  suffices h : 100 * (2 : ℚ) ^ (r * r) ≤ 347 * ∏ i : Fin r, ((2 ^ r - 2 ^ i.val : ℕ) : ℚ) by
    exact_mod_cast h
  have hscale : (∏ i : Fin r, ((2 ^ r - 2 ^ i.val : ℕ) : ℚ)) =
      (2 : ℚ) ^ (r * r) * ∏ i ∈ Finset.range r, (1 - (2 : ℚ) ^ i / 2 ^ r) := by
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((2 ^ r - 2 ^ i : ℕ) : ℚ)) r]
    calc
      _ = ∏ i ∈ Finset.range r, (2 : ℚ) ^ r * (1 - (2 : ℚ) ^ i / 2 ^ r) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi).le),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_sub, mul_one,
          mul_div_cancel₀ _ (by positivity)]
      _ = _ := by simp [Finset.prod_mul_distrib, pow_mul]
  rw [hscale, mul_left_comm, mul_comm 100]
  have hb : (100 : ℚ) ≤ 347 * ∏ i ∈ Finset.range r, (1 - 2 ^ i / 2 ^ r) := calc
    100 = 347 * (100 / 347) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (binaryDensity r) (by norm_num)
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- A codimension fiber in a binary vector space is at most 3.47 times the
leading power of two in its Gaussian binomial coefficient. -/
theorem hundred_mul_card_binaryCodimension_le {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (r : ℕ) :
    100 * Nat.card {S : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ S) = r} ≤
      347 * 2 ^ (r * (Module.finrank (ZMod 2) V - r)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  by_cases hr : r ≤ Module.finrank (ZMod 2) V
  · refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ (r * r) from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc 347, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hr]
    calc
      (100 * Nat.card (BinaryCodimension V r)) * 2 ^ (r * r) =
          Nat.card (BinaryCodimension V r) * (100 * 2 ^ (r * r)) := by ac_rfl
      _ ≤ Nat.card (BinaryCodimension V r) *
          (347 * Nat.card (BinaryCoordinates r ≃ₗ[ZMod 2] BinaryCoordinates r)) :=
        Nat.mul_le_mul_left _ (hundred_mul_pow_square_le r)
      _ = 347 * (Nat.card (BinaryCodimension V r) *
          Nat.card (BinaryCoordinates r ≃ₗ[ZMod 2] BinaryCoordinates r)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (card_binaryCodimension_mul_card_linearEquiv_le r)
  · let _ : IsEmpty (BinaryCodimension V r) := ⟨fun S => hr (by
      rw [← S.2]
      exact LinearMap.finrank_le_finrank_of_surjective S.1.mkQ_surjective)⟩
    change 100 * Nat.card (BinaryCodimension V r) ≤ _
    simp

/-- The binary linear automorphisms form at least a quarter of all endomorphisms. -/
theorem pow_sq_le_four_mul_card_binaryLinearAut (r : ℕ) :
    2 ^ (r * r) ≤ 4 * Nat.card ((Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)) := by
  have h := hundred_mul_pow_square_le r
  change 100 * 2 ^ (r * r) ≤ 347 * Nat.card ((Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)) at h
  omega

/-- A codimension fiber in a binary vector space is at most four times the
leading power of two in its Gaussian binomial coefficient. -/
theorem card_binaryCodimension_le_four_mul_pow {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (r : ℕ) :
    Nat.card {S : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ S) = r} ≤
      4 * 2 ^ (r * (Module.finrank (ZMod 2) V - r)) := by
  have h := hundred_mul_card_binaryCodimension_le (V := V) r
  omega

variable {G : Type*} [Group G]

/-- The index of the layer is two to the dimension of its vector space. -/
theorem exponentTwoLayer_relIndex (R : Subgroup G) [R.Normal] [Group.FG R] :
    (exponentTwoLayer R).relIndex R = 2 ^ Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := finite_exponentTwoLayerSpace R
  let _ : Module.Finite (ZMod 2) (ExponentTwoLayerSpace R) := Module.Finite.of_finite
  change Nat.card (ExponentTwoLayerSpace R) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- Ganea's bound controls the change in the dimension of the layer along a descent. -/
theorem exponentTwoLayer_finrank_le_of_finiteIndex [Group.FG G] {R N : Subgroup G}
    [R.Normal] [N.Normal] [N.FiniteIndex] {ι : Type*} [Finite ι] (x : ι → G) (hNR : N ≤ R)
    (hRN : exponentTwoLayer R ≤ N) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hx : Subgroup.closure (Set.range x) = ⊤) {r : ℕ} (hr : N.relIndex R = 2 ^ r) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) + r * Nat.card ι := by
  let _ := Subgroup.finiteIndex_of_le hNR
  obtain ⟨s, hs, hbound⟩ := exists_exponentTwoGanea_of_finiteIndex x hNR hRN hPhi hx
  have hrs : s = r := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) (hs.symm.trans hr)
  subst s
  rw [exponentTwoLayer_relIndex, exponentTwoLayer_relIndex, ← pow_add] at hbound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hbound

/-- An index `2 ^ r` fiber is bounded by 3.47 times its leading power of two. -/
theorem hundred_mul_card_exponentTwoIntermediate_relIndex_le (R : Subgroup G) [R.Normal]
    [Group.FG R] (r : ℕ) :
    100 * Nat.card {N : Set.Icc (exponentTwoLayer R) R // N.1.relIndex R = 2 ^ r} ≤
      347 * 2 ^ (r * (Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) - r)) := by
  rw [card_exponentTwoIntermediate_relIndex]
  let _ := finite_exponentTwoLayerSpace R
  exact hundred_mul_card_binaryCodimension_le r

/-- An index `2 ^ r` fiber is bounded by four times its leading power of two. -/
theorem card_exponentTwoIntermediate_relIndex_le_four_mul_pow (R : Subgroup G) [R.Normal]
    [Group.FG R] (r : ℕ) :
    Nat.card {N : Set.Icc (exponentTwoLayer R) R // N.1.relIndex R = 2 ^ r} ≤
      4 * 2 ^ (r * (Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) - r)) := by
  rw [card_exponentTwoIntermediate_relIndex]
  let _ := finite_exponentTwoLayerSpace R
  exact card_binaryCodimension_le_four_mul_pow r

end Erdos1160

/-- info: 'Erdos1160.hundred_mul_card_exponentTwoIntermediate_relIndex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hundred_mul_card_exponentTwoIntermediate_relIndex_le

/--
info: 'Erdos1160.card_exponentTwoIntermediate_relIndex_le_four_mul_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoIntermediate_relIndex_le_four_mul_pow

/-- info: 'Erdos1160.exponentTwoLayer_finrank_le_of_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.exponentTwoLayer_finrank_le_of_finiteIndex
