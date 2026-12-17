module

public import Erdos1160.RankFiveMixedSixteenInversionCount
import Mathlib.Tactic.Abel

/-!
# Automorphism coordinates for the mixed kernel of order sixteen

An automorphism preserves parity in the order-four coordinate. Its action
on the two elementary coordinates is invertible after taking the quotient
by the doubles.
-/

@[expose] public section

namespace Erdos1160

/-- The elementary summand of the mixed kernel. -/
abbrev MixedSixteenPlane := Fin 2 → ZMod 2

/-- The two columns of an invertible map on the elementary summand. -/
abbrev MixedSixteenTwoPlaneBasis :=
  {t : MixedSixteenPlane × MixedSixteenPlane // t.1 ≠ 0 ∧ t.2 ≠ 0 ∧ t.1 ≠ t.2}

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "W" => MixedSixteenPlane

local instance fourTwoTwoAutFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × W))
local instance fourTwoTwoAutDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × W))

/-- Twice the binary coordinate, interpreted in the cyclic group of order four. -/
def mixedSixteenDouble (x : ZMod 2) : ZMod 4 := 2 * (x.val : ZMod 4)

theorem mixedSixteenDouble_add (x y : ZMod 2) :
    mixedSixteenDouble (x + y) = mixedSixteenDouble x + mixedSixteenDouble y :=
  (by decide +kernel : ∀ a b : ZMod 2, mixedSixteenDouble (a + b) =
    mixedSixteenDouble a + mixedSixteenDouble b) x y

theorem mixedSixteenDouble_injective : Function.Injective mixedSixteenDouble := by
  intro x y h
  exact (by decide +kernel : ∀ a b : ZMod 2, mixedSixteenDouble a = mixedSixteenDouble b → a = b) x y h

@[simp] theorem mixedSixteenDouble_zero : mixedSixteenDouble 0 = 0 := by decide +kernel

/-- The binary functional specified by a row. -/
def mixedSixteenLinearRow (b y : W) : ZMod 2 := b 0 * y 0 + b 1 * y 1

@[simp] theorem mixedSixteenLinearRow_add (b y z : W) :
    mixedSixteenLinearRow b (y + z) = mixedSixteenLinearRow b y + mixedSixteenLinearRow b z := by
  simp only [mixedSixteenLinearRow, Pi.add_apply, mul_add]
  abel

@[simp] theorem mixedSixteenLinearRow_add_row (b c y : W) :
    mixedSixteenLinearRow (b + c) y = mixedSixteenLinearRow b y + mixedSixteenLinearRow c y := by
  simp only [mixedSixteenLinearRow, Pi.add_apply, add_mul]
  abel

@[simp] theorem mixedSixteenLinearRow_zero (b : W) : mixedSixteenLinearRow b 0 = 0 := by
  simp [mixedSixteenLinearRow]

@[simp] theorem mixedSixteenLinearRow_smul (b y : W) (e : ZMod 2) :
    mixedSixteenLinearRow b (e • y) = e * mixedSixteenLinearRow b y := by
  rcases (by decide +kernel : ∀ f : ZMod 2, f = 0 ∨ f = 1) e with rfl | rfl <;> simp

/-- The action associated with the two ordered columns. -/
def mixedSixteenLinearMap (T : MixedSixteenTwoPlaneBasis) (y : W) : W :=
  y 0 • T.val.1 + y 1 • T.val.2

@[simp] theorem mixedSixteenLinearMap_add (T : MixedSixteenTwoPlaneBasis) (y z : W) :
    mixedSixteenLinearMap T (y + z) = mixedSixteenLinearMap T y + mixedSixteenLinearMap T z := by
  simp only [mixedSixteenLinearMap, Pi.add_apply, add_smul]
  abel

@[simp] theorem mixedSixteenLinearMap_zero (T : MixedSixteenTwoPlaneBasis) :
    mixedSixteenLinearMap T 0 = 0 := by
  simp [mixedSixteenLinearMap]

@[simp] theorem mixedSixteenLinearMap_smul (T : MixedSixteenTwoPlaneBasis) (e : ZMod 2) (y : W) :
    mixedSixteenLinearMap T (e • y) = e • mixedSixteenLinearMap T y := by
  rcases (by decide +kernel : ∀ f : ZMod 2, f = 0 ∨ f = 1) e with rfl | rfl <;> simp

theorem mixedSixteenLinearMap_injective (T : MixedSixteenTwoPlaneBasis) :
    Function.Injective (mixedSixteenLinearMap T) := by
  intro a b h
  exact (by decide +kernel : ∀ (U : MixedSixteenTwoPlaneBasis) (x y : W),
    mixedSixteenLinearMap U x = mixedSixteenLinearMap U y → x = y) T a b h

theorem mixedSixteenLinearMap_bijective (T : MixedSixteenTwoPlaneBasis) :
    Function.Bijective (mixedSixteenLinearMap T) :=
  ⟨mixedSixteenLinearMap_injective T, Finite.surjective_of_injective (mixedSixteenLinearMap_injective T)⟩


theorem mixedSixteenLinearMap_injective_in_basis : Function.Injective mixedSixteenLinearMap := by
  intro T U h
  apply Subtype.ext
  apply Prod.ext
  · have h₀ := congrFun h (Pi.single 0 (1 : ZMod 2))
    simpa [mixedSixteenLinearMap] using h₀
  · have h₁ := congrFun h (Pi.single 1 (1 : ZMod 2))
    simpa [mixedSixteenLinearMap] using h₁

/-- The columns for the identity map of the elementary summand. -/
def mixedSixteenPlaneIdentity : MixedSixteenTwoPlaneBasis :=
  ⟨(Pi.single 0 1, Pi.single 1 1), by decide +kernel⟩

@[simp] theorem mixedSixteenLinearMap_identity (y : W) :
    mixedSixteenLinearMap mixedSixteenPlaneIdentity y = y :=
  (by decide +kernel : ∀ z : W, mixedSixteenLinearMap mixedSixteenPlaneIdentity z = z) y

@[simp] theorem mixedSixteenKernelParity_mul (x y : N₁₆) :
    inversionSixteenParity (x * y) = inversionSixteenParity x + inversionSixteenParity y :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).map_add x.toAdd.1 y.toAdd.1

private theorem double_parity_zero (e : ZMod 2) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (mixedSixteenDouble e) = 0 :=
  (by decide +kernel : ∀ x : ZMod 2,
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (mixedSixteenDouble x) = 0) e

/-- The computable formula for the automorphism coordinates. -/
def mixedSixteenFullMap (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N₁₆) : N₁₆ :=
  Multiplicative.ofAdd
    (z.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity z + mixedSixteenLinearRow b z.toAdd.2),
      mixedSixteenLinearMap T z.toAdd.2 + inversionSixteenParity z • c)

theorem mixedSixteenFullMap_mul (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (x y : N₁₆) :
    mixedSixteenFullMap d b c T (x * y) = mixedSixteenFullMap d b c T x * mixedSixteenFullMap d b c T y := by
  apply Multiplicative.toAdd.injective
  apply Prod.ext
  · change x.toAdd.1 + y.toAdd.1 +
      mixedSixteenDouble (d * inversionSixteenParity (x * y) +
        mixedSixteenLinearRow b (x.toAdd.2 + y.toAdd.2)) =
      (x.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity x + mixedSixteenLinearRow b x.toAdd.2)) +
      (y.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity y + mixedSixteenLinearRow b y.toAdd.2))
    rw [mixedSixteenKernelParity_mul, mul_add, mixedSixteenLinearRow_add,
      add_add_add_comm, mixedSixteenDouble_add]
    abel
  · change mixedSixteenLinearMap T (x.toAdd.2 + y.toAdd.2) + inversionSixteenParity (x * y) • c =
      (mixedSixteenLinearMap T x.toAdd.2 + inversionSixteenParity x • c) +
      (mixedSixteenLinearMap T y.toAdd.2 + inversionSixteenParity y • c)
    rw [mixedSixteenLinearMap_add, mixedSixteenKernelParity_mul, add_smul]
    abel

private theorem fullMap_parity (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    inversionSixteenParity (mixedSixteenFullMap d b c T z) = inversionSixteenParity z := by
  change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (z.toAdd.1 +
    mixedSixteenDouble (d * inversionSixteenParity z + mixedSixteenLinearRow b z.toAdd.2)) =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z.toAdd.1
  rw [map_add, double_parity_zero, add_zero]

theorem mixedSixteenFullMap_injective (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    Function.Injective (mixedSixteenFullMap d b c T) := by
  intro x y h
  have hp : inversionSixteenParity x = inversionSixteenParity y := by
    simpa only [fullMap_parity] using congrArg inversionSixteenParity h
  have hs := congrArg (fun z : N₁₆ => z.toAdd.2) h
  change mixedSixteenLinearMap T x.toAdd.2 + inversionSixteenParity x • c =
    mixedSixteenLinearMap T y.toAdd.2 + inversionSixteenParity y • c at hs
  rw [hp] at hs
  have he := mixedSixteenLinearMap_injective T (add_right_cancel hs)
  have hf := congrArg (fun z : N₁₆ => z.toAdd.1) h
  change x.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity x + mixedSixteenLinearRow b x.toAdd.2) =
    y.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity y + mixedSixteenLinearRow b y.toAdd.2) at hf
  rw [hp, he] at hf
  exact Multiplicative.toAdd.injective (Prod.ext (add_right_cancel hf) he)

/-- The automorphism with the specified order-four and elementary coordinates. -/
noncomputable def mixedSixteenFullAut (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    MulAut N₁₆ :=
  MulEquiv.ofBijective
    ({ toFun := mixedSixteenFullMap d b c T
       map_one' := by
         apply Multiplicative.toAdd.injective
         change (0 + mixedSixteenDouble (d * inversionSixteenParity (1 : N₁₆) + mixedSixteenLinearRow b 0),
           mixedSixteenLinearMap T 0 + inversionSixteenParity (1 : N₁₆) • c) = (0, 0)
         rw [show inversionSixteenParity (1 : N₁₆) = 0 by decide +kernel]
         simp
       map_mul' := mixedSixteenFullMap_mul d b c T } : N₁₆ →* N₁₆)
    ⟨mixedSixteenFullMap_injective d b c T, Finite.surjective_of_injective (mixedSixteenFullMap_injective d b c T)⟩

theorem mixedSixteenFullAut_apply (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    (mixedSixteenFullAut d b c T z).toAdd =
      (z.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity z + mixedSixteenLinearRow b z.toAdd.2),
        mixedSixteenLinearMap T z.toAdd.2 + inversionSixteenParity z • c) := rfl

@[simp] theorem mixedSixteenFullAut_parity (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    inversionSixteenParity (mixedSixteenFullAut d b c T z) = inversionSixteenParity z :=
  fullMap_parity d b c T z


theorem mixedSixteenFullAut_first (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    (mixedSixteenFullAut d b c T z).toAdd.1 =
      z.toAdd.1 + mixedSixteenDouble (d * inversionSixteenParity z + mixedSixteenLinearRow b z.toAdd.2) :=
  rfl

theorem mixedSixteenFullAut_second (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    (mixedSixteenFullAut d b c T z).toAdd.2 =
      mixedSixteenLinearMap T z.toAdd.2 + inversionSixteenParity z • c :=
  rfl

theorem mixedSixteenFullAut_mul_first (d₁ d₂ : ZMod 2) (b₁ b₂ c₁ c₂ : W)
    (T₁ T₂ : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    ((mixedSixteenFullAut d₁ b₁ c₁ T₁ * mixedSixteenFullAut d₂ b₂ c₂ T₂) z).toAdd.1 =
      z.toAdd.1 + mixedSixteenDouble
        ((d₁ + d₂ + mixedSixteenLinearRow b₁ c₂) * inversionSixteenParity z +
          (mixedSixteenLinearRow b₂ z.toAdd.2 + mixedSixteenLinearRow b₁ (mixedSixteenLinearMap T₂ z.toAdd.2))) := by
  rw [MulAut.mul_apply, mixedSixteenFullAut_first, mixedSixteenFullAut_first,
    mixedSixteenFullAut_parity, mixedSixteenFullAut_second, mixedSixteenLinearRow_add,
    mixedSixteenLinearRow_smul, add_assoc, ← mixedSixteenDouble_add, add_mul, add_mul]
  congr 2
  rw [mul_comm (inversionSixteenParity z) (mixedSixteenLinearRow b₁ c₂)]
  abel

theorem mixedSixteenFullAut_mul_second (d₁ d₂ : ZMod 2) (b₁ b₂ c₁ c₂ : W)
    (T₁ T₂ : MixedSixteenTwoPlaneBasis) (z : N₁₆) :
    ((mixedSixteenFullAut d₁ b₁ c₁ T₁ * mixedSixteenFullAut d₂ b₂ c₂ T₂) z).toAdd.2 =
      mixedSixteenLinearMap T₁ (mixedSixteenLinearMap T₂ z.toAdd.2) +
        inversionSixteenParity z • (mixedSixteenLinearMap T₁ c₂ + c₁) := by
  rw [MulAut.mul_apply, mixedSixteenFullAut_second, mixedSixteenFullAut_parity,
    mixedSixteenFullAut_second, mixedSixteenLinearMap_add, mixedSixteenLinearMap_smul, smul_add, add_assoc]

private def fourGenerator : N₁₆ := Multiplicative.ofAdd (1, 0)
private def planeGenerator (i : Fin 2) : N₁₆ := Multiplicative.ofAdd (0, Pi.single i 1)

private theorem generator_word : ∀ z : N₁₆,
    fourGenerator ^ z.toAdd.1.val * planeGenerator 0 ^ (z.toAdd.2 0).val * planeGenerator 1 ^ (z.toAdd.2 1).val = z := by
  decide +kernel

private theorem odd_generator_image : ∀ x : N₁₆, x ^ 2 ≠ 1 →
    x.toAdd.1 = 1 + mixedSixteenDouble ((x.toAdd.1.val / 2 : ℕ) : ZMod 2) ∧ x ^ 2 = fourGenerator ^ 2 := by
  decide +kernel

private theorem even_generator_image : ∀ x : N₁₆, x ^ 2 = 1 →
    x.toAdd.1 = mixedSixteenDouble ((x.toAdd.1.val / 2 : ℕ) : ZMod 2) := by
  decide +kernel

private theorem trivial_second_of_involution : ∀ x : N₁₆, x ^ 2 = 1 → x.toAdd.2 = 0 →
    x = 1 ∨ x = fourGenerator ^ 2 := by
  decide +kernel

private theorem fullAut_apply_g (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    mixedSixteenFullAut d b c T fourGenerator = Multiplicative.ofAdd (1 + mixedSixteenDouble d, c) := by
  apply Multiplicative.toAdd.injective
  rw [mixedSixteenFullAut_apply]
  change (1 + mixedSixteenDouble (d * inversionSixteenParity fourGenerator + mixedSixteenLinearRow b 0),
    mixedSixteenLinearMap T 0 + inversionSixteenParity fourGenerator • c) = _
  rw [show inversionSixteenParity fourGenerator = 1 by decide +kernel]
  simp

private theorem fullAut_apply_v_zero (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    mixedSixteenFullAut d b c T (planeGenerator 0) = Multiplicative.ofAdd (mixedSixteenDouble (b 0), T.val.1) := by
  apply Multiplicative.toAdd.injective
  rw [mixedSixteenFullAut_apply]
  change (0 + mixedSixteenDouble (d * inversionSixteenParity (planeGenerator 0) + mixedSixteenLinearRow b (Pi.single 0 1)),
    mixedSixteenLinearMap T (Pi.single 0 1) + inversionSixteenParity (planeGenerator 0) • c) = _
  rw [show inversionSixteenParity (planeGenerator 0) = 0 by decide +kernel]
  simp [mixedSixteenLinearRow, mixedSixteenLinearMap]

private theorem fullAut_apply_v_one (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    mixedSixteenFullAut d b c T (planeGenerator 1) = Multiplicative.ofAdd (mixedSixteenDouble (b 1), T.val.2) := by
  apply Multiplicative.toAdd.injective
  rw [mixedSixteenFullAut_apply]
  change (0 + mixedSixteenDouble (d * inversionSixteenParity (planeGenerator 1) + mixedSixteenLinearRow b (Pi.single 1 1)),
    mixedSixteenLinearMap T (Pi.single 1 1) + inversionSixteenParity (planeGenerator 1) • c) = _
  rw [show inversionSixteenParity (planeGenerator 1) = 0 by decide +kernel]
  simp [mixedSixteenLinearRow, mixedSixteenLinearMap]

/-- Every automorphism of the mixed kernel has the prescribed coordinate form. -/
theorem mixed_sixteen_automorphism_coordinates (α : MulAut N₁₆) :
    ∃ (d : ZMod 2) (b c : W) (T : MixedSixteenTwoPlaneBasis), α = mixedSixteenFullAut d b c T := by
  have hg : (α fourGenerator) ^ 2 ≠ 1 := by
    intro h
    apply (by decide +kernel : fourGenerator ^ 2 ≠ 1)
    apply α.injective
    rwa [map_pow, map_one]
  have hg₂ : α (fourGenerator ^ 2) = fourGenerator ^ 2 := (map_pow α fourGenerator 2).trans (odd_generator_image _ hg).2
  have hv (i : Fin 2) : (α (planeGenerator i)) ^ 2 = 1 := by
    rw [← map_pow, (by decide +kernel : ∀ j : Fin 2, planeGenerator j ^ 2 = 1) i, map_one]
  have hvn (i : Fin 2) : (α (planeGenerator i)).toAdd.2 ≠ 0 := by
    intro h
    rcases trivial_second_of_involution _ (hv i) h with he | he
    · exact (by decide +kernel : ∀ j : Fin 2, planeGenerator j ≠ 1) i (α.injective (he.trans (map_one α).symm))
    · exact (by decide +kernel : ∀ j : Fin 2, planeGenerator j ≠ fourGenerator ^ 2) i (α.injective (he.trans hg₂.symm))
  have hvne : (α (planeGenerator 0)).toAdd.2 ≠ (α (planeGenerator 1)).toAdd.2 := by
    intro h
    let w := planeGenerator 0 * planeGenerator 1
    have hw : (α w) ^ 2 = 1 := by
      rw [← map_pow, show w ^ 2 = 1 by decide +kernel, map_one]
    have hw₂ : (α w).toAdd.2 = 0 := by
      rw [show α w = α (planeGenerator 0) * α (planeGenerator 1) from map_mul α _ _]
      change (α (planeGenerator 0)).toAdd.2 + (α (planeGenerator 1)).toAdd.2 = 0
      rw [h]
      funext i
      exact CharTwo.add_self_eq_zero _
    rcases trivial_second_of_involution _ hw hw₂ with he | he
    · exact (by decide +kernel : w ≠ 1) (α.injective (he.trans (map_one α).symm))
    · exact (by decide +kernel : w ≠ fourGenerator ^ 2) (α.injective (he.trans hg₂.symm))
  let T : MixedSixteenTwoPlaneBasis :=
    ⟨((α (planeGenerator 0)).toAdd.2, (α (planeGenerator 1)).toAdd.2), hvn 0, hvn 1, hvne⟩
  let d : ZMod 2 := ((α fourGenerator).toAdd.1.val / 2 : ℕ)
  let b (i : Fin 2) : ZMod 2 := ((α (planeGenerator i)).toAdd.1.val / 2 : ℕ)
  let c := (α fourGenerator).toAdd.2
  let β := mixedSixteenFullAut d b c T
  have heqg : β fourGenerator = α fourGenerator := by
    rw [fullAut_apply_g]
    exact Multiplicative.toAdd.injective (Prod.ext (odd_generator_image _ hg).1.symm rfl)
  have heq₀ : β (planeGenerator 0) = α (planeGenerator 0) := by
    rw [fullAut_apply_v_zero]
    exact Multiplicative.toAdd.injective (Prod.ext (even_generator_image _ (hv 0)).symm rfl)
  have heq₁ : β (planeGenerator 1) = α (planeGenerator 1) := by
    rw [fullAut_apply_v_one]
    exact Multiplicative.toAdd.injective (Prod.ext (even_generator_image _ (hv 1)).symm rfl)
  refine ⟨d, b, c, T, (MulEquiv.ext fun z => ?_).symm⟩
  let w := fourGenerator ^ z.toAdd.1.val * planeGenerator 0 ^ (z.toAdd.2 0).val * planeGenerator 1 ^ (z.toAdd.2 1).val
  change β z = α z
  calc
    β z = β w := congrArg β (generator_word z).symm
    _ = α w := by
      dsimp only [w]
      simp only [map_mul, map_pow, heqg, heq₀, heq₁]
    _ = α z := congrArg α (generator_word z)

end Erdos1160

/-- info: 'Erdos1160.mixed_sixteen_automorphism_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_sixteen_automorphism_coordinates
