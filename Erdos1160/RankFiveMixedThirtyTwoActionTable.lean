module

public import Erdos1160.RankFiveMixedSixteenActionCharts

import Mathlib.Tactic.FinCases
import all Erdos1160.RankFiveMixedSixteenActionCharts

/-!
# Marked actions on the cyclic sixteen times cyclic two kernel

The involutions that fix the quotient by squares and their elementary
image charts are checked on the two coordinates.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- The product of cyclic groups of orders sixteen and two. -/
abbrev MixedAbelianKernelThirtyTwo := Multiplicative (ZMod 16 × ZMod 2)

local notation "N" => MixedAbelianKernelThirtyTwo
local notation "Q" => RankFiveMixedBinaryQuotient

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 16 × ZMod 2))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 16 × ZMod 2))

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private local instance mixedThirtyTwoKleinFintype : Fintype Klein :=
  inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
private local instance mixedThirtyTwoKleinDecidableEq : DecidableEq Klein :=
  inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private local instance mixedThirtyTwoRowFintype (j : Fin 15) : Fintype (RowDomain j) :=
  inferInstanceAs (Fintype (Fin (mixedSixteenChartRank j) → ZMod 2))
private local instance mixedThirtyTwoRowDecidableEq (j : Fin 15) : DecidableEq (RowDomain j) :=
  inferInstanceAs (DecidableEq (Fin (mixedSixteenChartRank j) → ZMod 2))

private def mixedThirtyTwoReduction : N →* Klein :=
  ((ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2)).toAddMonoidHom.prodMap
    (AddMonoidHom.id (ZMod 2))).toMultiplicative

private theorem mixedThirtyTwoReduction_surjective : Function.Surjective mixedThirtyTwoReduction := by
  unfold Function.Surjective
  decide +kernel

private theorem mixedThirtyTwoReduction_ker :
    mixedThirtyTwoReduction.ker = (powMonoidHom 2 : N →* N).range := by
  ext z
  change mixedThirtyTwoReduction z = 1 ↔ ∃ a : N, a ^ 2 = z
  exact (by decide +kernel : ∀ b : N, mixedThirtyTwoReduction b = 1 ↔ ∃ a : N, a ^ 2 = b) z

/-- The possible marked actions, indexed by the multiplier and the image of
the order-two generator. -/
def mixedThirtyTwoMap (i : Fin 8) (z : N) : N :=
  let a : ZMod 16 := ![1, 7, 9, 15] (Fin.ofNat 4 (i.val / 2))
  let b : ZMod 16 := (i.val % 2 : ℕ)
  Multiplicative.ofAdd (a * z.toAdd.1 + 8 * b * (z.toAdd.2.val : ZMod 16), z.toAdd.2)

/-- Each coordinate action preserves the kernel operation. -/
theorem mixedThirtyTwoMap_mul :
    ∀ (i : Fin 8) (a b : N), mixedThirtyTwoMap i (a * b) = mixedThirtyTwoMap i a * mixedThirtyTwoMap i b := by
  intro i
  fin_cases i <;> decide +kernel

/-- Each coordinate action is its own inverse. -/
theorem mixedThirtyTwoMap_involutive :
    ∀ (i : Fin 8) (z : N), mixedThirtyTwoMap i (mixedThirtyTwoMap i z) = z := by
  decide +kernel

/-- The eight involutions that fix the quotient modulo squares. -/
def mixedThirtyTwoAut (i : Fin 8) : MulAut N where
  toFun := mixedThirtyTwoMap i
  invFun := mixedThirtyTwoMap i
  left_inv := mixedThirtyTwoMap_involutive i
  right_inv := mixedThirtyTwoMap_involutive i
  map_mul' := mixedThirtyTwoMap_mul i

private def generatorSixteen : N := Multiplicative.ofAdd (1, 0)
private def generatorTwo : N := Multiplicative.ofAdd (0, 1)

private theorem mixedThirtyTwo_generator_word :
    ∀ z : N, generatorSixteen ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val = z := by
  decide +kernel

private theorem mixedThirtyTwo_odd_word : ∀ x : N,
    mixedThirtyTwoReduction x = mixedThirtyTwoReduction generatorSixteen →
      generatorSixteen ^ x.toAdd.1.val = x := by
  decide +kernel

private theorem mixedThirtyTwo_generator_images : ∀ x y : N,
    mixedThirtyTwoReduction x = mixedThirtyTwoReduction generatorSixteen →
    x ^ x.toAdd.1.val = generatorSixteen →
    mixedThirtyTwoReduction y = mixedThirtyTwoReduction generatorTwo → y ^ 2 = 1 →
    ∃ i : Fin 8, mixedThirtyTwoMap i generatorSixteen = x ∧ mixedThirtyTwoMap i generatorTwo = y := by
  decide +kernel

private theorem mixedThirtyTwoAut_exhaustive (α : MulAut N) (hα : α ^ 2 = 1)
    (hfix : ∀ x : N, mixedThirtyTwoReduction (α x) = mixedThirtyTwoReduction x) :
    ∃ i : Fin 8, mixedThirtyTwoAut i = α := by
  let x := α generatorSixteen
  let y := α generatorTwo
  have hx : x ^ x.toAdd.1.val = generatorSixteen := by
    change (α generatorSixteen) ^ x.toAdd.1.val = generatorSixteen
    rw [← map_pow α, mixedThirtyTwo_odd_word x (hfix generatorSixteen)]
    exact congrArg (fun a : MulAut N => a generatorSixteen) hα
  have hy : y ^ 2 = 1 := by
    change (α generatorTwo) ^ 2 = 1
    rw [← map_pow, show generatorTwo ^ 2 = 1 by decide +kernel, map_one]
  obtain ⟨i, hi, hj⟩ := mixedThirtyTwo_generator_images x y
    (hfix generatorSixteen) hx (hfix generatorTwo) hy
  refine ⟨i, MulEquiv.ext fun z => ?_⟩
  let w := generatorSixteen ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val
  have hw : w = z := mixedThirtyTwo_generator_word z
  calc
    (mixedThirtyTwoAut i) z = (mixedThirtyTwoAut i) w := congrArg (mixedThirtyTwoAut i) hw.symm
    _ = α w := by
      change (mixedThirtyTwoAut i) (generatorSixteen ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val) =
        α (generatorSixteen ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val)
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      exact congrArg₂ (· * ·) (congrArg (· ^ z.toAdd.1.val) hi) (congrArg (· ^ z.toAdd.2.val) hj)
    _ = α z := congrArg α hw

private theorem mixedThirtyTwoAut_injective : Function.Injective mixedThirtyTwoAut := by
  intro i j h
  have hcheck : ∀ a b : Fin 8,
      (mixedThirtyTwoMap a generatorSixteen, mixedThirtyTwoMap a generatorTwo) =
        (mixedThirtyTwoMap b generatorSixteen, mixedThirtyTwoMap b generatorTwo) → a = b := by
    decide +kernel
  exact hcheck i j (congrArg (fun α : MulAut N => (α generatorSixteen, α generatorTwo)) h)

private theorem mixedThirtyTwoAut_zero : mixedThirtyTwoAut 0 = 1 :=
  MulEquiv.ext ((by decide +kernel : ∀ z : N, mixedThirtyTwoMap 0 z = z))

private theorem mixedThirtyTwoAut_mul (i j : Fin 8) :
    mixedThirtyTwoAut (i ^^^ j) = mixedThirtyTwoAut i * mixedThirtyTwoAut j := by
  apply MulEquiv.ext
  exact (by decide +kernel : ∀ (a b : Fin 8) (z : N),
    mixedThirtyTwoMap (a ^^^ b) z = mixedThirtyTwoMap a (mixedThirtyTwoMap b z)) i j

/-- The index of a marked action reuses the binary subgroup basis table. -/
def mixedThirtyTwoChartIndex (j : Fin 15) (i : Fin 5) : Fin 8 :=
  Fin.ofNat 8 ((mixedSixteenChartRow j i).val / 2)

private theorem mixedThirtyTwoChartIndex_basis (j : Fin 15) (hDim : mixedSixteenChartRank j ≤ 5)
    (i : Fin 5) :
    mixedSixteenRowValue j (Multiplicative.ofAdd
      (fun k : Fin (mixedSixteenChartRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim k))) = mixedThirtyTwoChartIndex j i := by
  let f (a : Fin 16) : Fin 8 := Fin.ofNat 8 (a.val / 2)
  have hf : ∀ t : Fin 8, f (mixedSixteenEvenIndex t) = t := by decide +kernel
  have hb := congrArg f (mixedSixteenRow_basis j hDim i)
  rw [hf] at hb
  exact hb

private def mixedThirtyTwoRowHom (j : Fin 15) : RowDomain j →* MulAut N where
  toFun v := mixedThirtyTwoAut (mixedSixteenRowValue j v)
  map_one' := by
    have h := (by decide +kernel : ∀ r : Fin 15, mixedSixteenRowValue r 1 = 0) j
    change mixedThirtyTwoAut (mixedSixteenRowValue j 1) = 1
    rw [h, mixedThirtyTwoAut_zero]
  map_mul' v w := by
    have h := (by decide +kernel : ∀ (r : Fin 15) (a b : RowDomain r),
      mixedSixteenRowValue r (a * b) = mixedSixteenRowValue r a ^^^ mixedSixteenRowValue r b) j v w
    change mixedThirtyTwoAut (mixedSixteenRowValue j (v * w)) =
      mixedThirtyTwoAut (mixedSixteenRowValue j v) * mixedThirtyTwoAut (mixedSixteenRowValue j w)
    rw [h, mixedThirtyTwoAut_mul]

private theorem mixedThirtyTwoRowHom_injective (j : Fin 15) :
    Function.Injective (mixedThirtyTwoRowHom j) := by
  intro v w h
  have hv : mixedSixteenRowValue j v = mixedSixteenRowValue j w := mixedThirtyTwoAut_injective h
  exact (by decide +kernel : ∀ (r : Fin 15) (a b : RowDomain r),
    mixedSixteenRowValue r a = mixedSixteenRowValue r b → a = b) j v w hv

private theorem mixedThirtyTwoRowHom_apply (j : Fin 15) (v : RowDomain j) :
    mixedThirtyTwoRowHom j v = mixedThirtyTwoAut (mixedSixteenRowValue j v) := rfl

end Erdos1160
