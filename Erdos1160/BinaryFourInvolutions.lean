module

public import Erdos1160.BinarySquareZeroCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.NormNum

/-!
# Involutions of the elementary abelian group of order sixteen

A square-one automorphism differs from the identity by a square-zero
linear map. Its rank is at most two. Count the possible kernels and the
maps from the corresponding quotients into those kernels.
-/

@[expose] public section

namespace Erdos1160

private abbrev FourSpace := Fin 4 → ZMod 2

private abbrev SquareZeroRank (r : ℕ) :=
  {f : FourSpace →ₗ[ZMod 2] FourSpace //
    f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r}

private theorem square_zero_rank_le (f : FourSpace →ₗ[ZMod 2] FourSpace)
    (hf : f.comp f = 0) : Module.finrank (ZMod 2) f.range ≤ 2 := by
  have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr hf)
  have hd := f.finrank_range_add_finrank_ker
  have hfour : Module.finrank (ZMod 2) FourSpace = 4 := by simp [FourSpace]
  rw [hfour] at hd
  omega

private theorem card_square_zero_rank_le (r B : ℕ)
    (hB : Nat.card {K : Submodule (ZMod 2) FourSpace //
      Module.finrank (ZMod 2) (FourSpace ⧸ K) = r} ≤ B) :
    Nat.card (SquareZeroRank r) ≤ B * 2 ^ (r * (4 - r)) := by
  let C := {K : Submodule (ZMod 2) FourSpace //
    Module.finrank (ZMod 2) (FourSpace ⧸ K) = r}
  let D := Σ K : C, (FourSpace ⧸ K.val) →ₗ[ZMod 2] K.val
  let code (f : SquareZeroRank r) : D :=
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
      congrArg (fun a : D => ((a.2 (a.1.val.mkQ x)).val : FourSpace)) h
  let : Finite (Submodule (ZMod 2) FourSpace) := Finite.of_injective
    (fun K : Submodule (ZMod 2) FourSpace => (K : Set FourSpace)) SetLike.coe_injective
  let (K : C) : Finite ((FourSpace ⧸ K.val) →ₗ[ZMod 2] K.val) := by
    let : Finite (FourSpace ⧸ K.val) := Finite.of_surjective K.val.mkQ K.val.mkQ_surjective
    exact Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype C := Fintype.ofFinite _
  have hcard (K : C) :
      Nat.card ((FourSpace ⧸ K.val) →ₗ[ZMod 2] K.val) = 2 ^ (r * (4 - r)) := by
    have h := K.val.finrank_quotient_add_finrank
    have hfour : Module.finrank (ZMod 2) FourSpace = 4 := by simp [FourSpace]
    rw [K.property, hfour] at h
    have hk : Module.finrank (ZMod 2) K.val = 4 - r := by omega
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Module.finrank_linearMap,
      K.property, hk]
  calc
    Nat.card (SquareZeroRank r) ≤ Nat.card D := Nat.card_le_card_of_injective code hcode
    _ = Nat.card C * 2 ^ (r * (4 - r)) := by
      rw [show D = (Σ K : C, (FourSpace ⧸ K.val) →ₗ[ZMod 2] K.val) from rfl, Nat.card_sigma]
      simp only [hcard, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hB

private theorem card_square_zero_rank_zero_le :
    Nat.card (SquareZeroRank 0) ≤ 3 := by
  refine (card_square_zero_rank_le 0 3 ?_).trans_eq (by decide)
  have h := hundred_mul_card_binaryCodimension_le (V := FourSpace) 0
  simp only [Nat.zero_mul, Nat.pow_zero, mul_one] at h
  omega

private theorem card_square_zero_rank_one_le :
    Nat.card (SquareZeroRank 1) ≤ 216 := by
  refine (card_square_zero_rank_le 1 27 ?_).trans_eq (by decide)
  have h := hundred_mul_card_binaryCodimension_le (V := FourSpace) 1
  have hfour : Module.finrank (ZMod 2) FourSpace = 4 := by simp [FourSpace]
  rw [hfour] at h
  omega

private theorem card_square_zero_rank_two_le :
    Nat.card (SquareZeroRank 2) ≤ 880 := by
  refine (card_square_zero_rank_le 2 55 ?_).trans_eq (by decide)
  have h := hundred_mul_card_binaryCodimension_le (V := FourSpace) 2
  have hfour : Module.finrank (ZMod 2) FourSpace = 4 := by simp [FourSpace]
  rw [hfour] at h
  omega

private theorem four_space_add_self (x : FourSpace) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- There are at most 1099 square-one automorphisms of the elementary
abelian group of order sixteen. -/
theorem card_square_one_mulAut_elementary_sixteen_le :
    Nat.card {e : MulAut (Multiplicative (Fin 4 → ZMod 2)) // e ^ 2 = 1} ≤ 1099 := by
  let A := {e : MulAut (Multiplicative FourSpace) // e ^ 2 = 1}
  let f (e : A) : FourSpace →ₗ[ZMod 2] FourSpace :=
    let a : FourSpace ≃+ FourSpace := e.val.toAdditive
    a.toAddMonoidHom.toZModLinearMap 2
  have h_inv (e : A) (x : FourSpace) : f e (f e x) = x := by
    have hx : e.val (e.val (Multiplicative.ofAdd x)) = Multiplicative.ofAdd x := by
      simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
        congrArg (fun t : MulAut (Multiplicative FourSpace) => t (Multiplicative.ofAdd x)) e.property
    exact congrArg Multiplicative.toAdd hx
  let u (e : A) : FourSpace →ₗ[ZMod 2] FourSpace := f e + LinearMap.id
  have hu (e : A) : (u e).comp (u e) = 0 := by
    apply LinearMap.ext
    intro x
    change f e (f e x + x) + (f e x + x) = 0
    rw [map_add, h_inv]
    calc
      (x + f e x) + (f e x + x) = (x + x) + (f e x + f e x) := by ac_rfl
      _ = 0 := by rw [four_space_add_self, four_space_add_self, zero_add]
  let r (e : A) : Fin 3 := ⟨_, Nat.lt_succ_of_le (square_zero_rank_le (u e) (hu e))⟩
  let B := Σ j : Fin 3, SquareZeroRank j.val
  let code (e : A) : B := ⟨r e, ⟨u e, hu e, rfl⟩⟩
  have hcode : Function.Injective code := by
    intro e d h
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have he := congrArg (fun z : B => z.2.val (Multiplicative.toAdd x)) h
    have hx : f e (Multiplicative.toAdd x) = f d (Multiplicative.toAdd x) :=
      add_right_cancel (show
        f e (Multiplicative.toAdd x) + Multiplicative.toAdd x =
          f d (Multiplicative.toAdd x) + Multiplicative.toAdd x from he)
    exact congrArg (Multiplicative.ofAdd : FourSpace → Multiplicative FourSpace) hx
  let : Finite (MulAut (Multiplicative FourSpace)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Finite (FourSpace →ₗ[ZMod 2] FourSpace) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  calc
    Nat.card A ≤ Nat.card B := Nat.card_le_card_of_injective code hcode
    _ = Nat.card (SquareZeroRank 0) + Nat.card (SquareZeroRank 1) + Nat.card (SquareZeroRank 2) := by
      rw [show B = (Σ j : Fin 3, SquareZeroRank j.val) from rfl, Nat.card_sigma, Fin.sum_univ_three]
      rfl
    _ ≤ 1099 := by
      have h₀ := card_square_zero_rank_zero_le
      have h₁ := card_square_zero_rank_one_le
      have h₂ := card_square_zero_rank_two_le
      omega

/-- info: 'Erdos1160.card_square_one_mulAut_elementary_sixteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_square_one_mulAut_elementary_sixteen_le

end Erdos1160
