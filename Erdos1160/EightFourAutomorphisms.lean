module

public import Erdos1160.EightFourActionData
public import Erdos1160.RankFiveMixedSixteenActionRange
import Mathlib.Tactic.FinCases

/-!
# The coordinate automorphisms of cyclic eight times cyclic four

The 64 automorphisms fixing the quotient by squares have a checked
coordinate model and multiplication law.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- The direct product of cyclic groups of orders eight and four. -/
abbrev EightFourKernel := Multiplicative (ZMod 8 × ZMod 4)

local instance : Fintype EightFourKernel := inferInstanceAs (Fintype (ZMod 8 × ZMod 4))
local instance : DecidableEq EightFourKernel := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 4))

private abbrev Parity := Multiplicative (ZMod 2 × ZMod 2)

private local instance : Fintype Parity := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
private local instance : DecidableEq Parity := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private def eightFourParity : EightFourKernel →* Parity :=
  (((ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).prod
    ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.snd _ _))).toMultiplicative

private theorem eightFourParity_surjective : Function.Surjective eightFourParity := by decide +kernel

private theorem eightFourParity_kernel :
    ∀ z : EightFourKernel, eightFourParity z = 1 ↔ ∃ a : EightFourKernel, a ^ 2 = z := by
  decide +kernel

private def firstGenerator : EightFourKernel := Multiplicative.ofAdd (1, 0)
private def secondGenerator : EightFourKernel := Multiplicative.ofAdd (0, 1)

private abbrev Index := Fin 64
private abbrev Row := Fin 425

/-- The order-eight coordinate of the first generator image. -/
def eightFourACoeff (i : Fin 64) : ℕ := 2 * (i.val / 16) + 1
/-- The order-eight coordinate of the second generator image. -/
def eightFourBCoeff (i : Fin 64) : ℕ := 2 * (i.val / 4 % 4)
/-- The order-four coordinate of the first generator image. -/
def eightFourCCoeff (i : Fin 64) : ℕ := 2 * (i.val / 2 % 2)
/-- The order-four coordinate of the second generator image. -/
def eightFourDCoeff (i : Fin 64) : ℕ := 2 * (i.val % 2) + 1

/-- The action in coordinates before bundling it as a group automorphism. -/
def eightFourMap (i : Fin 64) (z : EightFourKernel) : EightFourKernel :=
  Multiplicative.ofAdd
    ((eightFourACoeff i : ZMod 8) * z.toAdd.1 + (eightFourBCoeff i : ZMod 8) * z.toAdd.2.val,
     (eightFourCCoeff i : ZMod 4) * (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) z.toAdd.1) +
       (eightFourDCoeff i : ZMod 4) * z.toAdd.2)

/-- The index of the inverse coordinate action. -/
def eightFourInverse (i : Fin 64) : Fin 64 :=
  Fin.ofNat 64 eightFourInverseCodes[i.val]!

private theorem evenScale_add : ∀ (k : Fin 4) (x y : ZMod 4),
    ((2 * k.val : ℕ) : ZMod 8) * (x + y).val =
      ((2 * k.val : ℕ) : ZMod 8) * x.val + ((2 * k.val : ℕ) : ZMod 8) * y.val := by
  decide +kernel

/-- The coordinate action preserves multiplication. -/
theorem eightFourMap_mul (i : Fin 64) (x y : EightFourKernel) :
    eightFourMap i (x * y) = eightFourMap i x * eightFourMap i y := by
  apply Multiplicative.toAdd.injective
  apply Prod.ext
  · let a : ZMod 8 := (eightFourACoeff i : ℕ)
    let b : ZMod 8 := (eightFourBCoeff i : ℕ)
    let k : Fin 4 := ⟨i.val / 4 % 4, Nat.mod_lt _ (by decide)⟩
    have hb := evenScale_add k x.toAdd.2 y.toAdd.2
    change b * (x.toAdd.2 + y.toAdd.2).val = b * x.toAdd.2.val + b * y.toAdd.2.val at hb
    change a * (x.toAdd.1 + y.toAdd.1) + b * (x.toAdd.2 + y.toAdd.2).val =
      (a * x.toAdd.1 + b * x.toAdd.2.val) + (a * y.toAdd.1 + b * y.toAdd.2.val)
    rw [mul_add, hb]
    ac_rfl
  · let c : ZMod 4 := (eightFourCCoeff i : ℕ)
    let d : ZMod 4 := (eightFourDCoeff i : ℕ)
    let f := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
    change c * f (x.toAdd.1 + y.toAdd.1) + d * (x.toAdd.2 + y.toAdd.2) =
      (c * f x.toAdd.1 + d * x.toAdd.2) + (c * f y.toAdd.1 + d * y.toAdd.2)
    rw [map_add, mul_add, mul_add]
    ac_rfl

/-- The inverse coordinate action is a left inverse. -/
theorem eightFourMap_left_inverse (i : Fin 64) :
    ∀ z : EightFourKernel, eightFourMap (eightFourInverse i) (eightFourMap i z) = z := by
  fin_cases i <;> decide +kernel

/-- The inverse coordinate action is a right inverse. -/
theorem eightFourMap_right_inverse (i : Fin 64) :
    ∀ z : EightFourKernel, eightFourMap i (eightFourMap (eightFourInverse i) z) = z := by
  fin_cases i <;> decide +kernel

/-- The automorphisms of the mixed kernel that fix its binary quotient. -/
def eightFourAut (i : Fin 64) : MulAut EightFourKernel where
  toFun := eightFourMap i
  invFun := eightFourMap (eightFourInverse i)
  left_inv := eightFourMap_left_inverse i
  right_inv := eightFourMap_right_inverse i
  map_mul' := eightFourMap_mul i

private theorem eightFour_word :
    ∀ z : EightFourKernel, firstGenerator ^ z.toAdd.1.val * secondGenerator ^ z.toAdd.2.val = z := by
  decide +kernel

private theorem eightFourAut_ext (a b : MulAut EightFourKernel)
    (h₁ : a firstGenerator = b firstGenerator) (h₂ : a secondGenerator = b secondGenerator) :
    a = b := by
  apply MulEquiv.ext
  intro z
  let w := firstGenerator ^ z.toAdd.1.val * secondGenerator ^ z.toAdd.2.val
  have hw : w = z := eightFour_word z
  calc
    a z = a w := congrArg a hw.symm
    _ = b w := by simp only [w, map_mul, map_pow, h₁, h₂]
    _ = b z := congrArg b hw

private theorem eightFour_images :
    ∀ x y : EightFourKernel, eightFourParity x = eightFourParity firstGenerator →
      eightFourParity y = eightFourParity secondGenerator → y ^ 4 = 1 →
      ∃ i : Index, eightFourMap i firstGenerator = x ∧ eightFourMap i secondGenerator = y := by
  decide +kernel

private theorem eightFourAut_cover (a : MulAut EightFourKernel)
    (ha : ∀ z, eightFourParity (a z) = eightFourParity z) : ∃ i, eightFourAut i = a := by
  have hy : (a secondGenerator) ^ 4 = 1 := by
    rw [← map_pow, show secondGenerator ^ 4 = 1 by decide +kernel, map_one]
  obtain ⟨i, h₁, h₂⟩ := eightFour_images _ _ (ha _) (ha _) hy
  exact ⟨i, eightFourAut_ext _ _ h₁ h₂⟩

private theorem eightFourAut_injective : Function.Injective eightFourAut := by
  intro i j h
  have hh := congrArg (fun a : MulAut EightFourKernel => (a firstGenerator, a secondGenerator)) h
  exact (by decide +kernel : ∀ i j : Index,
    (eightFourMap i firstGenerator, eightFourMap i secondGenerator) =
      (eightFourMap j firstGenerator, eightFourMap j secondGenerator) → i = j) i j hh

private theorem eightFourAut_zero : eightFourAut 0 = 1 :=
  MulEquiv.ext (by decide +kernel : ∀ z : EightFourKernel, eightFourMap 0 z = z)

private def eightFourIndexMul (i j : Index) : Index :=
  let a := (eightFourACoeff i * eightFourACoeff j + eightFourBCoeff i * eightFourCCoeff j) % 8
  let b := (eightFourACoeff i * eightFourBCoeff j + eightFourBCoeff i * eightFourDCoeff j) % 8
  let c := (eightFourCCoeff i * eightFourACoeff j + eightFourDCoeff i * eightFourCCoeff j) % 4
  let d := (eightFourCCoeff i * eightFourBCoeff j + eightFourDCoeff i * eightFourDCoeff j) % 4
  Fin.ofNat 64 (16 * (a / 2) + 4 * (b / 2) + 2 * (c / 2) + d / 2)

private theorem eightFourAut_mul (i j : Index) :
    eightFourAut (eightFourIndexMul i j) = eightFourAut i * eightFourAut j := by
  apply eightFourAut_ext
  · exact (by decide +kernel : ∀ i j : Index, eightFourMap (eightFourIndexMul i j) firstGenerator =
       eightFourMap i (eightFourMap j firstGenerator)) i j
  · exact (by decide +kernel : ∀ i j : Index, eightFourMap (eightFourIndexMul i j) secondGenerator =
       eightFourMap i (eightFourMap j secondGenerator)) i j

end Erdos1160
