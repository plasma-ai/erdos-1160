module

public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Logic.Equiv.Prod

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- A zero-based defining threshold leaves exactly the tail of each row
among the selected weight-two relations. -/
theorem card_simsSelectedRelations {s r : ℕ} (d : Fin s → ℕ) (hd : ∀ k, d k ≤ r) :
    Nat.card {p : Fin s × Fin r // d p.1 ≤ p.2.val} = ∑ k : Fin s, (r - d k) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (k : Fin s) (j : Fin r) => d k ≤ j.val)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  have hk := hd k
  apply Nat.card_eq_of_equiv_fin
  refine
    { toFun := fun j => ⟨j.val.val - d k, by
        have h := j.property
        have hj := j.val.isLt
        omega⟩
      invFun := fun j => ⟨⟨d k + j.val, by
        have hj := j.isLt
        omega⟩, by
          change d k ≤ d k + j.val
          omega⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    apply Subtype.ext
    apply Fin.ext
    change d k + (j.val.val - d k) = j.val.val
    exact Nat.add_sub_of_le j.property
  · intro j
    apply Fin.ext
    change d k + j.val - d k = j.val
    omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_simsSelectedRelations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsSelectedRelations
