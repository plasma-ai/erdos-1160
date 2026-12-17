module

public import Erdos1160.HigmanCount
public import Erdos1160.HigmanGaussianCard
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private abbrev OrderedIndependent (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    (m : ℕ) := {s : Fin m → V // LinearIndependent (ZMod 2) s}

private noncomputable def independentSpan {m : ℕ} (s : OrderedIndependent V m) :
    DimSubspace V m :=
  ⟨Submodule.span (ZMod 2) (Set.range s.val), by
    rw [finrank_span_eq_card s.property, Fintype.card_fin]⟩

private noncomputable def independentSpanFibreEquiv [Module.Finite (ZMod 2) V]
    {m : ℕ} (W : DimSubspace V m) :
    {s : OrderedIndependent V m // independentSpan s = W} ≃ OrderedIndependent W.val m where
  toFun s :=
    ⟨fun i => ⟨s.val.val i, by
      rw [← congrArg Subtype.val s.property]
      exact Submodule.subset_span ⟨i, rfl⟩⟩,
      LinearIndependent.of_comp W.val.subtype s.val.property⟩
  invFun s := by
    let t : OrderedIndependent V m :=
      ⟨W.val.subtype ∘ s.val,
        s.property.map' W.val.subtype (LinearMap.ker_eq_bot.mpr W.val.subtype_injective)⟩
    refine ⟨t, Subtype.ext (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
    · exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ (s.val i).property
    · rw [W.property]
      exact (independentSpan t).property.ge
  left_inv s := Subtype.ext (Subtype.ext rfl)
  right_inv s := Subtype.ext rfl

/-- Counting ordered independent tuples by the subspaces that they span gives
the product formula for the binary Gaussian coefficient. -/
theorem gaussCard_mul_glCard {n m : ℕ} (hmn : m ≤ n) :
    gaussCard n m * glCard m = ∏ i : Fin m, (2 ^ n - 2 ^ i.val) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin n → ZMod 2
  let X := DimSubspace V m
  let Y := OrderedIndependent V m
  let _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective
  let _ : Fintype X := Fintype.ofFinite X
  have hn : Module.finrank (ZMod 2) V = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hc (W : X) :
      Nat.card {s : Y // independentSpan s = W} = glCard m := by
    rw [Nat.card_congr (independentSpanFibreEquiv W),
      card_linearIndependent (le_of_eq W.property.symm), W.property]
    simp [glCard]
  calc
    gaussCard n m * glCard m = ∑ _ : X, glCard m := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
      rfl
    _ = ∑ W : X, Nat.card {s : Y // independentSpan s = W} :=
      Finset.sum_congr rfl fun W _ => (hc W).symm
    _ = Nat.card Y := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun s : Y => independentSpan s))
    _ = ∏ i : Fin m, (2 ^ n - 2 ^ i.val) := by
      rw [card_linearIndependent (hn.symm ▸ hmn), hn]
      simp

/-- The binary Gaussian coefficient as the quotient of two ordered tuple counts. -/
theorem gaussCard_eq_product_div {n m : ℕ} (hmn : m ≤ n) :
    gaussCard n m = (∏ i : Fin m, (2 ^ n - 2 ^ i.val)) / glCard m := by
  have hpos : 0 < glCard m := by
    unfold glCard
    exact Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (gaussCard_mul_glCard hmn)

theorem gaussCard_one_eq {n : ℕ} (hn : 1 ≤ n) :
    gaussCard n 1 = 2 ^ n - 1 := by
  rw [gaussCard_eq_product_div hn]
  norm_num [glCard, Fin.prod_univ_succ]

theorem gaussCard_two_eq {n : ℕ} (hn : 2 ≤ n) :
    gaussCard n 2 = ((2 ^ n - 1) * (2 ^ n - 2)) / 6 := by
  rw [gaussCard_eq_product_div hn]
  norm_num [glCard, Fin.prod_univ_succ]

theorem gaussCard_three_eq {n : ℕ} (hn : 3 ≤ n) :
    gaussCard n 3 = ((2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4)) / 168 := by
  rw [gaussCard_eq_product_div hn]
  norm_num [glCard, Fin.prod_univ_succ, Nat.mul_assoc]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gaussCard_eq_product_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gaussCard_eq_product_div
