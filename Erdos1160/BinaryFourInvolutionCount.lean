module

public import Erdos1160.HigmanGaussianExact
public import Erdos1160.HigmanLinearAutOrder
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Involutions in the four-dimensional binary linear group

Adding the identity converts an involution to a square-zero map. Its
kernel and its injective map from the quotient into the kernel determine it.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem card_four_square_zero_rank_le (hV : Module.finrank (ZMod 2) V = 4) (r : Fin 3) :
    Nat.card {f : V →ₗ[(ZMod 2)] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r.val} ≤
      (![1, 120, 210] : Fin 3 → ℕ) r := by
  classical
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let A := {f : V →ₗ[(ZMod 2)] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r.val}
  let C := Higman.DimSubspace V (4 - r.val)
  let B (W : C) := {f : (V ⧸ W.val) →ₗ[(ZMod 2)] W.val // Function.Injective f}
  let code (f : A) : Σ W : C, B W := by
    have hk := f.val.finrank_range_add_finrank_ker
    rw [hV, f.property.2] at hk
    let W : C := ⟨f.val.ker, by omega⟩
    have hi : f.val.range ≤ f.val.ker := LinearMap.range_le_ker_iff.mpr f.property.1
    let incl := Submodule.inclusion hi
    exact ⟨W, ⟨incl.comp f.val.quotKerEquivRange.toLinearMap,
      (Submodule.inclusion_injective hi).comp f.val.quotKerEquivRange.injective⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simpa only [code, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
      Submodule.mkQ_apply, LinearMap.quotKerEquivRange_apply_mk] using
      congrArg (fun a : Σ W : C, B W => ((a.2.val (a.1.val.mkQ x)).val : V)) h
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let : Fintype C := Fintype.ofFinite _
  let (W : C) : Finite (V ⧸ W.val) :=
    Finite.of_surjective W.val.mkQ W.val.mkQ_surjective
  let (W : C) : Finite ((V ⧸ W.val) →ₗ[ZMod 2] W.val) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let (W : C) : Finite (B W) := inferInstanceAs (Finite {f : (V ⧸ W.val) →ₗ[ZMod 2] W.val //
    Function.Injective f})
  let cap : Fin 3 → ℕ := ![1, 8, 6]
  have hB (W : C) : Nat.card (B W) ≤ cap r := by
    have hd := W.val.finrank_quotient_add_finrank
    have hW : Module.finrank (ZMod 2) W.val = 4 - r.val := W.property
    rw [hW, hV] at hd
    have hQ : Module.finrank (ZMod 2) (V ⧸ W.val) = r.val := by omega
    have hMap : Nat.card ((V ⧸ W.val) →ₗ[(ZMod 2)] W.val) = 2 ^ ((4 - r.val) * r.val) := by
      rw [Module.natCard_eq_pow_finrank (K := (ZMod 2)), Nat.card_zmod, Module.finrank_linearMap, hQ, hW]
      congr 1
      exact Nat.mul_comm _ _
    fin_cases r
    · exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hMap
    · exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hMap
    · let l : (V ⧸ W.val) ≃ₗ[(ZMod 2)] (Fin 2 → ZMod 2) :=
        (Module.finBasisOfFinrankEq (ZMod 2) (V ⧸ W.val) hQ).equivFun
      let e : W.val ≃ₗ[(ZMod 2)] (Fin 2 → ZMod 2) :=
        (Module.finBasisOfFinrankEq (ZMod 2) W.val (by simpa using hW)).equivFun
      let lift (f : B _) : (Fin 2 → ZMod 2) ≃ₗ[(ZMod 2)] (Fin 2 → ZMod 2) :=
        (l.symm.trans (LinearEquiv.ofBijective f.val ⟨f.property,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (hQ.trans (by simpa using hW.symm))).mp f.property⟩)).trans e
      have hLift : Function.Injective lift := by
        intro f g h
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        apply e.injective
        have he := congrArg (fun a : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) => a (l x)) h
        change e (f.val (l.symm (l x))) = e (g.val (l.symm (l x))) at he
        simpa only [l.symm_apply_apply] using he
      let : Finite ((Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) :=
        Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let u := (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := (ZMod 2))).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin 2 → ZMod 2))
      refine (Nat.card_le_card_of_injective lift hLift).trans_eq ?_
      rw [← Nat.card_congr u.toEquiv, Matrix.card_GL_field, ZMod.card]
      decide +kernel
  calc
    Nat.card A ≤ Nat.card (Σ W : C, B W) := Nat.card_le_card_of_injective code hinj
    _ = ∑ W : C, Nat.card (B W) := Nat.card_sigma
    _ ≤ ∑ _ : C, cap r := Finset.sum_le_sum fun W _ => hB W
    _ = Nat.card C * cap r := by simp [← Nat.card_eq_fintype_card]
    _ = _ := by
      rw [Higman.card_dimSubspace_eq_gaussCard, hV, Higman.gaussCard_eq_product_div (by omega)]
      fin_cases r <;> decide +kernel

/-- At most 331 linear automorphisms of a binary space of dimension four
have square one. -/
theorem card_binary_four_involutions_le (hV : Module.finrank (ZMod 2) V = 4) :
    Nat.card {e : V ≃ₗ[(ZMod 2)] V // Function.Involutive e} ≤ 331 := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let A := {e : V ≃ₗ[(ZMod 2)] V // Function.Involutive e}
  let B (r : Fin 3) := {f : V →ₗ[(ZMod 2)] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r.val}
  have hself (x : V) : x + x = 0 := by
    rw [← two_smul (ZMod 2), show (2 : (ZMod 2)) = 0 by decide, zero_smul]
  let code (e : A) : Σ r, B r := by
    let f := e.val.toLinearMap + LinearMap.id
    have hsq : f.comp f = 0 := by
      ext x
      change e.val (e.val x + x) + (e.val x + x) = 0
      rw [map_add, e.property x]
      calc
        _ = (x + x) + (e.val x + e.val x) := by ac_rfl
        _ = 0 := by rw [hself x, hself (e.val x), zero_add]
    have hr := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr hsq)
    have ht := f.finrank_range_add_finrank_ker
    rw [hV] at ht
    exact ⟨⟨Module.finrank (ZMod 2) f.range, by omega⟩, f, hsq, rfl⟩
  have hinj : Function.Injective code := by
    intro e g h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact add_right_cancel (congrArg (fun u : Σ r, B r => u.2.val x) h)
  let : Finite (V →ₗ[(ZMod 2)] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  calc
    Nat.card A ≤ Nat.card (Σ r, B r) := Nat.card_le_card_of_injective code hinj
    _ = ∑ r, Nat.card (B r) := Nat.card_sigma
    _ ≤ ∑ r : Fin 3, (![1, 120, 210] : Fin 3 → ℕ) r :=
      Finset.sum_le_sum fun r _ => card_four_square_zero_rank_le hV r
    _ = 331 := by decide +kernel

/-- info: 'Erdos1160.card_binary_four_involutions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_binary_four_involutions_le

end Erdos1160
