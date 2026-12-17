module

public import Erdos1160.HigmanGaussianCard
public import Erdos1160.HigmanLinearAutOrder
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Submodule

namespace Erdos1160.Higman

/-- The Gaussian cardinality is the number of independent tuples divided by the number of bases. -/
theorem gaussCard_eq_product_div {n m : ℕ} (hm : m ≤ n) :
    gaussCard n m = (∏ i : Fin m, (2 ^ n - 2 ^ (i : ℕ))) / glCard m := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin n → ZMod 2
  let X := {x : Fin m → V // LinearIndependent (ZMod 2) x}
  let W := DimSubspace V m
  let encode (x : X) : W :=
    ⟨span (ZMod 2) (Set.range x.val), (finrank_span_eq_card x.property).trans (Fintype.card_fin m)⟩
  let F (S : W) := {x : X // encode x = S}
  let L (S : W) := {x : Fin m → S.val // LinearIndependent (ZMod 2) x}
  let lift (S : W) (x : F S) (i : Fin m) : S.val :=
    ⟨x.val.val i, (congrArg Subtype.val x.property) ▸ subset_span ⟨i, rfl⟩⟩
  let liftMap (S : W) (x : F S) : L S :=
    ⟨lift S x, LinearIndependent.of_comp S.val.subtype x.val.property⟩
  let lower (S : W) (x : L S) : X :=
    ⟨S.val.subtype ∘ x.val, x.property.map' S.val.subtype S.val.ker_subtype⟩
  have hlower (S : W) (x : L S) : encode (lower S x) = S := by
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (x.val i).property
    · exact S.property.trans_le (encode (lower S x)).property.ge
  let e (S : W) : F S ≃ L S :=
    { toFun := liftMap S
      invFun := fun x => ⟨lower S x, hlower S x⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (funext fun _ => Subtype.ext rfl) }
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective
  let : Fintype W := Fintype.ofFinite W
  let : ∀ S, Finite (F S) := fun _ => Subtype.finite
  have hL (S : W) : Nat.card (L S) = glCard m := by
    have h := card_linearIndependent (K := ZMod 2) (V := S.val) S.property.ge
    rw [S.property, ZMod.card] at h
    exact h
  have hprod : Nat.card X = ∏ i : Fin m, (2 ^ n - 2 ^ (i : ℕ)) := by
    have hdim : Module.finrank (ZMod 2) V = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have h := card_linearIndependent (K := ZMod 2) (V := V) (hm.trans hdim.ge)
    rwa [hdim, ZMod.card] at h
  have hcard : Nat.card X = gaussCard n m * glCard m := by
    calc
      _ = Nat.card (Σ S, F S) := Nat.card_congr (Equiv.sigmaFiberEquiv encode).symm
      _ = ∑ S : W, Nat.card (F S) := Nat.card_sigma
      _ = ∑ _ : W, glCard m := Finset.sum_congr rfl fun S _ => (Nat.card_congr (e S)).trans (hL S)
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card]
        rfl
  have : Finite (AddAut (Fin m → ZMod 2)) := finite_addAut m
  have hpos : 0 < glCard m := (card_addAut_eq_glCard m) ▸ Nat.card_pos
  rw [← hprod, hcard, Nat.mul_div_cancel _ hpos]

/-- A subspace cannot have dimension greater than its ambient space. -/
theorem gaussCard_eq_zero_of_lt {n m : ℕ} (h : n < m) : gaussCard n m = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsEmpty (DimSubspace (Fin n → ZMod 2) m) := ⟨fun S => by
    have hs := S.val.finrank_le
    rw [S.property, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hs
    exact (not_le_of_gt h) hs⟩
  exact Nat.card_of_isEmpty

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gaussCard_eq_product_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gaussCard_eq_product_div
