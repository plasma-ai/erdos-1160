module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- The subspaces of a binary vector space of a specified dimension. -/
abbrev DimSubspace (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (m : ℕ) :=
  {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = m}

/-- The binary Gaussian coefficient as a cardinality. -/
noncomputable def gaussCard (n m : ℕ) : ℕ :=
  Nat.card (DimSubspace (Fin n → ZMod 2) m)

private theorem binary_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The subspace count depends only on the dimension of the binary vector space. -/
theorem card_dimSubspace_eq_gaussCard (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (m : ℕ) :
    Nat.card (DimSubspace V m) = gaussCard (Module.finrank (ZMod 2) V) m := by
  let _ := binary_prime
  let e := (Module.finBasis (ZMod 2) V).equivFun
  refine Nat.card_congr ((Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun W => ?_)
  exact Iff.of_eq (congrArg (· = m) (e.finrank_map_eq W).symm)


/-- Group subspace-indexed fibres by the dimension of their indexing subspace. -/
theorem card_sigma_smallSubspace_le_gauss_sum {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] (m n : ℕ)
    (β : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W ≤ m} → Type*)
    [∀ W, Finite (β W)]
    (hβ : ∀ W, Nat.card (β W) ≤ gaussCard n (m - Module.finrank (ZMod 2) W.val)) :
    Nat.card (Σ W, β W) ≤
      ∑ w : Fin (m + 1), gaussCard (Module.finrank (ZMod 2) V) w * gaussCard n (m - w) := by
  classical
  let _ := binary_prime
  let e := (Module.finBasis (ZMod 2) V).equivFun
  let _ : Finite V := Finite.of_equiv _ e.toEquiv.symm
  let _ : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let W₀ := {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W ≤ m}
  let _ : Fintype W₀ := Fintype.ofFinite W₀
  let dim (W : W₀) : Fin (m + 1) :=
    ⟨Module.finrank (ZMod 2) W.val, Nat.lt_succ_of_le W.property⟩
  let fibre (w : Fin (m + 1)) : {W : W₀ // dim W = w} ≃ DimSubspace V w :=
    { toFun := fun W => ⟨W.val.val, congrArg Fin.val W.property⟩
      invFun := fun W => ⟨⟨W.val, by rw [W.property]; exact Nat.le_of_lt_succ w.isLt⟩,
        Fin.ext W.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Nat.card (Σ W, β W) = ∑ W : W₀, Nat.card (β W) := Nat.card_sigma
    _ ≤ ∑ W : W₀, gaussCard n (m - (dim W : ℕ)) :=
      Finset.sum_le_sum fun W _ => hβ W
    _ = ∑ w : Fin (m + 1), gaussCard (Module.finrank (ZMod 2) V) w * gaussCard n (m - w) := by
      rw [← Fintype.sum_fiberwise' dim (fun w => gaussCard n (m - w))]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_congr (fibre w), card_dimSubspace_eq_gaussCard]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_dimSubspace_eq_gaussCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.Higman.card_dimSubspace_eq_gaussCard

/-- info: 'Erdos1160.Higman.card_sigma_smallSubspace_le_gauss_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.Higman.card_sigma_smallSubspace_le_gauss_sum
