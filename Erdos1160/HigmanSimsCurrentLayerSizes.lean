module

public import Erdos1160.HigmanSimsHomogeneousChartMarks

import Erdos1160.HigmanSimsCurrentCodeBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Exact binary cardinalities for the Sims layer and its adjoint kernel
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] [Finite G] {n : ℕ} {layout : SimsWeightChartLayout n 1}

/-- The recorded relative radix exponents add to the binary exponent
of the order of the consecutive layer. -/
theorem SimsActualWeightChart.card_homogeneousLayer_eq_two_pow (Y : SimsActualWeightChart G layout)
    {j : ℕ} (hj : 0 < j) :
    Nat.card (SimsReadAddLayer G j) = 2 ^ ∑ a, Y.radixExponent j a := by
  obtain ⟨e, _⟩ := exists_simsAbelianLayerRelativeNormalForm
    (simsWeightChartProjectedMarks layout Y.mark Y.mark_weight j) (Y.radixExponent j)
    (Y.layer_generates j hj) (Y.layer_relIndex j hj)
  calc
    _ = Nat.card ((a : Fin (layout.layerSize j)) → Fin (2 ^ Y.radixExponent j a)) := Nat.card_congr e.symm
    _ = ∏ a, 2 ^ Y.radixExponent j a := by rw [Nat.card_pi]; simp only [Nat.card_fin]
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- The image of an additive map from the actual layer has power-of-two
order. Its binary exponent is the saving in the size of the kernel. -/
theorem SimsActualWeightChart.homogeneousKernel_size {A : Type*} [AddCommGroup A]
    (Y : SimsActualWeightChart G layout) {j : ℕ} (hj : 0 < j) (f : SimsReadAddLayer G j →+ A) :
    let a := ∑ t, Y.radixExponent j t
    ∃ b ≤ a, Nat.card f.range = 2 ^ b ∧ Nat.card f.ker = 2 ^ (a - b) := by
  intro a
  have hA : Nat.card (SimsReadAddLayer G j) = 2 ^ a := Y.card_homogeneousLayer_eq_two_pow hj
  have hdiv : Nat.card f.range ∣ 2 ^ a := by
    rw [← hA, ← AddSubgroup.card_ker_mul_card_range f]
    exact dvd_mul_left _ _
  obtain ⟨b, hb, hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  exact ⟨b, hb, hpow, card_simsAdditiveKernel_eq_two_pow_sub f hb hA hpow⟩

end Erdos1160.Higman
