module

public import Erdos1160.MixedAbelianEightAutomorphisms

/-!
# Automorphisms of the cyclic eight times cyclic two kernel
-/

@[expose] public section

namespace Erdos1160

/-- The direct product of cyclic groups of orders eight and two. -/
abbrev MixedAbelianKernelSixteen := Multiplicative (ZMod 8 × ZMod 2)

local instance : Fintype MixedAbelianKernelSixteen := inferInstanceAs (Fintype (ZMod 8 × ZMod 2))
local instance : DecidableEq MixedAbelianKernelSixteen := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

/-- The automorphism coordinates record an odd multiplier and two binary entries. -/
def mixedSixteenMap (i : Fin 16) (z : MixedAbelianKernelSixteen) : MixedAbelianKernelSixteen :=
  let x := z.toAdd.1
  let y := z.toAdd.2
  let a : ZMod 8 := ((2 * (i.val / 4) + 1 : ℕ) : ZMod 8)
  let b : ZMod 8 := ((i.val / 2 % 2 : ℕ) : ZMod 8)
  let c : ZMod 2 := i.val
  Multiplicative.ofAdd (a * x + 4 * b * (y.val : ZMod 8),
    c * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) x + y)

def mixedSixteenInverseIndex (i : Fin 16) : Fin 16 :=
  if i.val % 4 = 3 then ⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ else i

theorem mixedSixteenMap_mul :
    ∀ (i : Fin 16) (x y : MixedAbelianKernelSixteen),
      mixedSixteenMap i (x * y) = mixedSixteenMap i x * mixedSixteenMap i y := by
  decide +kernel

theorem mixedSixteenMap_left_inverse :
    ∀ (i : Fin 16) (x : MixedAbelianKernelSixteen),
      mixedSixteenMap (mixedSixteenInverseIndex i) (mixedSixteenMap i x) = x := by
  decide +kernel

theorem mixedSixteenMap_right_inverse :
    ∀ (i : Fin 16) (x : MixedAbelianKernelSixteen),
      mixedSixteenMap i (mixedSixteenMap (mixedSixteenInverseIndex i) x) = x := by
  decide +kernel

/-- The sixteen automorphisms in the chosen coordinates. -/
def mixedSixteenAut (i : Fin 16) : MulAut MixedAbelianKernelSixteen where
  toFun := mixedSixteenMap i
  invFun := mixedSixteenMap (mixedSixteenInverseIndex i)
  left_inv := mixedSixteenMap_left_inverse i
  right_inv := mixedSixteenMap_right_inverse i
  map_mul' := mixedSixteenMap_mul i

private def generatorEight : MixedAbelianKernelSixteen := Multiplicative.ofAdd (1, 0)
private def generatorTwo : MixedAbelianKernelSixteen := Multiplicative.ofAdd (0, 1)

private theorem mixedSixteen_generator_word :
    ∀ z : MixedAbelianKernelSixteen,
      generatorEight ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val = z := by
  decide +kernel

private theorem mixedSixteen_generator_images :
    ∀ x y : MixedAbelianKernelSixteen, x ^ 4 ≠ 1 → y ^ 2 = 1 → y ≠ 1 → y ≠ x ^ 4 →
      ∃ i : Fin 16, mixedSixteenMap i generatorEight = x ∧ mixedSixteenMap i generatorTwo = y := by
  decide +kernel

/-- All automorphisms are covered by the coordinate table. -/
theorem mixedSixteenAut_surjective : Function.Surjective mixedSixteenAut := by
  intro α
  have hx : (α generatorEight) ^ 4 ≠ 1 := by
    intro h
    apply (by decide +kernel : generatorEight ^ 4 ≠ 1)
    apply α.injective
    rw [map_pow, map_one, h]
  have hy : (α generatorTwo) ^ 2 = 1 := by
    rw [← map_pow, show generatorTwo ^ 2 = 1 by decide +kernel, map_one]
  have hy₁ : α generatorTwo ≠ 1 := by
    intro h
    apply (by decide +kernel : generatorTwo ≠ 1)
    apply α.injective
    rw [map_one, h]
  have hy₄ : α generatorTwo ≠ (α generatorEight) ^ 4 := by
    rw [← map_pow]
    exact fun h => (by decide +kernel : generatorTwo ≠ generatorEight ^ 4) (α.injective h)
  obtain ⟨i, hi, hj⟩ := mixedSixteen_generator_images _ _ hx hy hy₁ hy₄
  refine ⟨i, MulEquiv.ext fun z => ?_⟩
  let w := generatorEight ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val
  have hw : w = z := mixedSixteen_generator_word z
  calc
    (mixedSixteenAut i) z = (mixedSixteenAut i) w := congrArg (mixedSixteenAut i) hw.symm
    _ = α w := by
      change (mixedSixteenAut i) (generatorEight ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val) =
        α (generatorEight ^ z.toAdd.1.val * generatorTwo ^ z.toAdd.2.val)
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      exact congrArg₂ (· * ·) (congrArg (· ^ z.toAdd.1.val) hi) (congrArg (· ^ z.toAdd.2.val) hj)
    _ = α z := congrArg α hw

/-- The coordinate table has no repeated automorphisms. -/
theorem mixedSixteenAut_injective : Function.Injective mixedSixteenAut := by
  intro i j h
  have he : ∀ a b : Fin 16,
      (mixedSixteenMap a generatorEight, mixedSixteenMap a generatorTwo) =
        (mixedSixteenMap b generatorEight, mixedSixteenMap b generatorTwo) → a = b := by
    decide +kernel
  exact he i j (congrArg (fun α : MulAut MixedAbelianKernelSixteen =>
    (α generatorEight, α generatorTwo)) h)

theorem mixedSixteenAut_zero : mixedSixteenAut 0 = 1 :=
  MulEquiv.ext ((by decide +kernel : ∀ z : MixedAbelianKernelSixteen, mixedSixteenMap 0 z = z))

end Erdos1160
