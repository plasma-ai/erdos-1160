module

public import Erdos1160.HigmanSimsSelectedThirdLayerBudget

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index

/-!
# Counting the joint current code in one excess
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- Conditional on one inner code, the whole outside tuple lies in a
translate of the product of the adjoint kernels. A single anchor for
each realized inner code suffices, with no choice added to the code. -/
theorem card_simsCurrentCode_le_of_kernelDifferences
    {M C O A B : Type*} [Finite C] [Finite O] [Finite A] [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (inside : M → C) (outside : M → O → A)
    (hinj : Function.Injective (fun x => (inside x, outside x)))
    (hφ : ∀ x y, inside x = inside y → ∀ j, φ (outside x j - outside y j) = 0) :
    Nat.card M ≤ Nat.card C * Nat.card φ.ker ^ Nat.card O := by
  classical
  let anchor (c : C) : O → A :=
    if hc : ∃ x : M, inside x = c then outside (Classical.choose hc) else 0
  have hanchor (x : M) (j : O) : φ (outside x j - anchor (inside x) j) = 0 := by
    have h : ∃ y : M, inside y = inside x := ⟨x, rfl⟩
    rw [show anchor (inside x) = outside (Classical.choose h) from dite_eq_left h]
    exact hφ x (Classical.choose h) (Classical.choose_spec h).symm j
  let f (x : M) : C × (O → φ.ker) :=
    (inside x, fun j => ⟨outside x j - anchor (inside x) j, hanchor x j⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hi : inside x = inside y := congrArg Prod.fst h
    have ho : outside x = outside y := by
      funext j
      have hv := congrArg (fun p : C × (O → φ.ker) => (p.2 j : A)) h
      change outside x j - anchor (inside x) j = outside y j - anchor (inside y) j at hv
      rw [hi] at hv
      have hc := congrArg (fun v : A => v + anchor (inside y) j) hv
      simpa only [sub_add_cancel] using hc
    exact hinj (Prod.ext hi ho)
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_prod, Nat.card_fun])

/-- Fix any prescribed pivot subset among the paid positions in each
inner row family. The remaining inner digits and the conditional outside
kernel tuples bound the number of distinct joint arrays. -/
theorem card_simsCurrentCode_with_fixedPivots_le
    {I O A B : Type*} [Fintype I] [Finite O] [Finite A] [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (D : I → Type*) [∀ i, Finite (D i)] (n r : I → ℕ)
    (sel : ∀ i, SimsOrderedSelection (n i) (r i))
    (M : Set (((i : I) → Fin (n i) → D i) × (O → A)))
    (value : (i : I) → Fin (n i) → D i)
    (hfixed : ∀ x : M, ∀ i j, j ∈ (sel i).val → x.val.1 i j = value i j)
    (hφ : ∀ x y : M, x.val.1 = y.val.1 → ∀ j, φ (x.val.2 j - y.val.2 j) = 0) :
    Nat.card M ≤ (∏ i, Nat.card (D i) ^ (n i - r i)) * Nat.card φ.ker ^ Nat.card O := by
  classical
  let J (i : I) := {j : Fin (n i) // j ∉ (sel i).val}
  let inside (x : M) (i : I) (j : J i) := x.val.1 i j.val
  have hinside {x y : M} (h : inside x = inside y) : x.val.1 = y.val.1 := by
    funext i j
    by_cases hj : j ∈ (sel i).val
    · exact (hfixed x i j hj).trans (hfixed y i j hj).symm
    · exact congrFun (congrFun h i) (⟨j, hj⟩ : J i)
  have hinj : Function.Injective (fun x : M => (inside x, x.val.2)) := by
    intro x y h
    have ho := congrArg (fun row : ((i : I) → J i → D i) × (O → A) => row.2) h
    exact Subtype.ext (Prod.ext (hinside (congrArg Prod.fst h)) ho)
  have hj (i : I) : Nat.card (J i) = n i - r i := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {j : Fin (n i) // j ∉ (sel i).val} = n i - r i
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, (Finset.mem_powersetCard.mp (sel i).property).2]
  have hc : Nat.card ((i : I) → J i → D i) = ∏ i, Nat.card (D i) ^ (n i - r i) := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.card_fun, hj]
  simpa only [hc] using card_simsCurrentCode_le_of_kernelDifferences φ inside
    (fun x => x.val.2) hinj (fun _ _ h => hφ _ _ (hinside h))

/-- Source and target have different grades. The rectangular additive
adjoint still has the exact kernel size from its image order. -/
theorem card_simsAdditiveKernel_eq_two_pow_sub {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) {a b : ℕ} (hb : b ≤ a)
    (hA : Nat.card A = 2 ^ a) (hφ : Nat.card φ.range = 2 ^ b) :
    Nat.card φ.ker = 2 ^ (a - b) := by
  apply Nat.mul_right_cancel (Nat.two_pow_pos b)
  calc
    Nat.card φ.ker * 2 ^ b = Nat.card A := by
      rw [← hφ, AddSubgroup.card_ker_mul_card_range]
    _ = 2 ^ (a - b) * 2 ^ b := by
      rw [hA, ← pow_add, Nat.sub_add_cancel hb]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsCurrentCode_with_fixedPivots_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsCurrentCode_with_fixedPivots_le
