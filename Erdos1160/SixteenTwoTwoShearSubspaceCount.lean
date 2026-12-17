module

public import Erdos1160.HigmanGaussianExact
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Small binary subspaces for the shear reference

Each of the two elementary abelian coordinate lines has dimension five.
Their common hyperplane has dimension four.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open scoped BigOperators

private theorem rankThreeBinarySubspaceCard_eq_sum (n : ℕ) :
    Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W ≤ 3} =
      ∑ i : Fin 4, Higman.gaussCard n i.val := by
  classical
  let V := Fin n → ZMod 2
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let e : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W ≤ 3} ≃
      (Σ i : Fin 4, Higman.DimSubspace V i.val) :=
    { toFun := fun W => ⟨⟨Module.finrank (ZMod 2) W.val, Nat.lt_succ_of_le W.property⟩,
        ⟨W.val, rfl⟩⟩
      invFun := fun W => ⟨W.2.val, W.2.property.trans_le (Nat.le_of_lt_succ W.1.isLt)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i, hi⟩, ⟨W, hW⟩⟩
        change Module.finrank (ZMod 2) W = i at hW
        subst i
        rfl }
  calc
    _ = Nat.card (Σ i : Fin 4, Higman.DimSubspace V i.val) := Nat.card_congr e
    _ = _ := Nat.card_sigma

private theorem gaussCard_zero (n : ℕ) : Higman.gaussCard n 0 = 1 := by
  simp [Higman.gaussCard_eq_product_div (Nat.zero_le n), Higman.glCard]

private theorem rankThreeBinarySubspaceCard_eq_formula (n : ℕ) (hn : 3 ≤ n) :
    Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W ≤ 3} =
      1 + ((2 ^ n - 1) + (((2 ^ n - 1) * (2 ^ n - 2)) / 6 +
        ((2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4)) / 168)) := by
  rw [rankThreeBinarySubspaceCard_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change Higman.gaussCard n 0 + (Higman.gaussCard n 1 +
    (Higman.gaussCard n 2 + Higman.gaussCard n 3)) = _
  rw [gaussCard_zero, Higman.gaussCard_one_eq ((by decide : 1 ≤ 3).trans hn),
    Higman.gaussCard_two_eq ((by decide : 2 ≤ 3).trans hn), Higman.gaussCard_three_eq hn]

/-- The binary four-space has sixty-six subspaces of dimension at most three. -/
theorem sixteenTwoTwo_rankThreeBinarySubspaceCard_four :
    Nat.card {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) W ≤ 3} = 66 := by
  exact (rankThreeBinarySubspaceCard_eq_formula 4 (by decide)).trans (by decide +kernel)

/-- The binary five-space has three hundred and forty-two subspaces of dimension at most three. -/
theorem sixteenTwoTwo_rankThreeBinarySubspaceCard_five :
    Nat.card {W : Submodule (ZMod 2) (Fin 5 → ZMod 2) // Module.finrank (ZMod 2) W ≤ 3} = 342 := by
  exact (rankThreeBinarySubspaceCard_eq_formula 5 (by decide)).trans (by decide +kernel)

private def appendZero : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun v := Fin.snoc v 0
  map_add' v w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Pi.add_apply, add_zero]
    · simp only [Fin.snoc_castSucc, Pi.add_apply]
  map_smul' c v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, RingHom.id_apply, Pi.smul_apply, smul_zero]
    · simp only [Fin.snoc_castSucc, RingHom.id_apply, Pi.smul_apply]

private theorem appendZero_injective : Function.Injective appendZero := by
  intro v w h
  funext i
  have hi := congrFun h i.castSucc
  change Fin.snoc (α := fun _ : Fin 5 => ZMod 2) v 0 i.castSucc =
    Fin.snoc (α := fun _ : Fin 5 => ZMod 2) w 0 i.castSucc at hi
  simpa only [Fin.snoc_castSucc] using hi

/-- The second line contributes at most two hundred and seventy-six new subspaces. -/
theorem sixteenTwoTwo_rankThreeBinarySubspaceOutsideLastZero_le :
    Nat.card {W : Submodule (ZMod 2) (Fin 5 → ZMod 2) //
      Module.finrank (ZMod 2) W ≤ 3 ∧ ¬ W ≤ LinearMap.ker (LinearMap.proj (4 : Fin 5))} ≤ 276 := by
  classical
  let V := Fin 5 → ZMod 2
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let Q := {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W ≤ 3}
  let K : Submodule (ZMod 2) V := LinearMap.ker (LinearMap.proj (4 : Fin 5))
  let Inside := {W : Q // W.val ≤ K}
  let Outside := {W : Q // ¬ W.val ≤ K}
  let f (W : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) W ≤ 3}) :
      Inside := by
    refine ⟨⟨W.val.map appendZero, ?_⟩, ?_⟩
    · rw [← (Submodule.equivMapOfInjective appendZero appendZero_injective W.val).finrank_eq]
      exact W.property
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hy
      change Fin.snoc (α := fun _ : Fin 5 => ZMod 2) x 0 (Fin.last 4) = 0
      exact Fin.snoc_last _ _
  have hf : Function.Injective f := by
    intro W U h
    apply Subtype.ext
    exact Submodule.map_injective_of_injective appendZero_injective
      (congrArg (fun W : Inside => W.val.val) h)
  have hInside : 66 ≤ Nat.card Inside := by
    rw [← sixteenTwoTwo_rankThreeBinarySubspaceCard_four]
    exact Nat.card_le_card_of_injective f hf
  have hsum : Nat.card Inside + Nat.card Outside = 342 := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun W : Q => W.val ≤ K))).trans
      sixteenTwoTwo_rankThreeBinarySubspaceCard_five
  let e : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W ≤ 3 ∧ ¬ W ≤ K} ≃ Outside :=
    { toFun := fun W => ⟨⟨W.val, W.property.1⟩, W.property.2⟩
      invFun := fun W => ⟨W.val.val, W.val.property, W.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W ≤ 3 ∧ ¬ W ≤ K} ≤ 276
  rw [Nat.card_congr e]
  exact Nat.le_of_add_le_add_left (show 66 + Nat.card Outside ≤ 66 + 276 from
    (Nat.add_le_add_right hInside _).trans_eq hsum)

end Erdos1160
