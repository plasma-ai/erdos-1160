module

public import Erdos1160.RankFiveFourTwoTwoAutomorphisms
import Mathlib.Tactic.Abel

/-!
# Automorphism coordinates for the mixed order-thirty-two kernel

An automorphism has an odd multiplier on the order-eight factor and an
invertible linear map on the elementary plane modulo the fourth powers.
-/

@[expose] public section

namespace Erdos1160

/-- The abelian kernel with cyclic factors of orders eight, two and two. -/
abbrev EightTwoTwoKernel := Multiplicative (ZMod 8 × MixedSixteenPlane)

local notation "N" => EightTwoTwoKernel
local notation "W" => MixedSixteenPlane

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × W))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × W))

/-- The binary reduction of the cyclic coordinate. -/
def eightTwoTwoParity (z : N) : ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) z.toAdd.1

@[simp] theorem eightTwoTwoParity_mul (x y : N) :
    eightTwoTwoParity (x * y) = eightTwoTwoParity x + eightTwoTwoParity y :=
  (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).map_add x.toAdd.1 y.toAdd.1

/-- The four units of the order-eight coordinate. -/
def eightTwoTwoScalar (d : Fin 4) : ZMod 8 := (2 * d.val + 1 : ℕ)

private theorem eightTwoTwoScalar_sq : ∀ d : Fin 4, eightTwoTwoScalar d * eightTwoTwoScalar d = 1 := by
  decide +kernel

/-- Embed a binary entry into the subgroup of order two of the cyclic factor. -/
def eightTwoTwoQuadruple (x : ZMod 2) : ZMod 8 := 4 * (x.val : ZMod 8)

@[simp] theorem eightTwoTwoQuadruple_zero : eightTwoTwoQuadruple 0 = 0 := by
  decide +kernel

theorem eightTwoTwoQuadruple_add (x y : ZMod 2) :
    eightTwoTwoQuadruple (x + y) = eightTwoTwoQuadruple x + eightTwoTwoQuadruple y :=
  (by decide +kernel : ∀ a b : ZMod 2,
    eightTwoTwoQuadruple (a + b) = eightTwoTwoQuadruple a + eightTwoTwoQuadruple b) x y

/-- The formula for the cyclic multiplier and the maps between the two factors. -/
def eightTwoTwoFullMap (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N) : N :=
  Multiplicative.ofAdd
    (eightTwoTwoScalar d * z.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b z.toAdd.2),
      mixedSixteenLinearMap T z.toAdd.2 + eightTwoTwoParity z • c)

theorem eightTwoTwoFullMap_mul (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis)
    (x y : N) : eightTwoTwoFullMap d b c T (x * y) =
      eightTwoTwoFullMap d b c T x * eightTwoTwoFullMap d b c T y := by
  apply Multiplicative.toAdd.injective
  apply Prod.ext
  · change eightTwoTwoScalar d * (x.toAdd.1 + y.toAdd.1) +
      eightTwoTwoQuadruple (mixedSixteenLinearRow b (x.toAdd.2 + y.toAdd.2)) =
      (eightTwoTwoScalar d * x.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b x.toAdd.2)) +
      (eightTwoTwoScalar d * y.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b y.toAdd.2))
    rw [mul_add, mixedSixteenLinearRow_add, eightTwoTwoQuadruple_add, add_add_add_comm]
  · change mixedSixteenLinearMap T (x.toAdd.2 + y.toAdd.2) + eightTwoTwoParity (x * y) • c =
      (mixedSixteenLinearMap T x.toAdd.2 + eightTwoTwoParity x • c) +
      (mixedSixteenLinearMap T y.toAdd.2 + eightTwoTwoParity y • c)
    rw [mixedSixteenLinearMap_add, eightTwoTwoParity_mul, add_smul, add_add_add_comm]

private theorem fullMap_parity (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N) :
    eightTwoTwoParity (eightTwoTwoFullMap d b c T z) = eightTwoTwoParity z := by
  let f := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have hd : f (eightTwoTwoScalar d) = 1 :=
    (by decide +kernel : ∀ a : Fin 4, f (eightTwoTwoScalar a) = 1) d
  have hquad : ∀ a : ZMod 2, f (eightTwoTwoQuadruple a) = 0 := by decide +kernel
  change f (eightTwoTwoScalar d * z.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b z.toAdd.2)) =
    f z.toAdd.1
  rw [map_add, map_mul, hd, hquad, one_mul, add_zero]

theorem eightTwoTwoFullMap_injective (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    Function.Injective (eightTwoTwoFullMap d b c T) := by
  intro x y h
  have hp : eightTwoTwoParity x = eightTwoTwoParity y := by
    simpa only [fullMap_parity] using congrArg eightTwoTwoParity h
  have hs := congrArg (fun z : N => z.toAdd.2) h
  change mixedSixteenLinearMap T x.toAdd.2 + eightTwoTwoParity x • c =
    mixedSixteenLinearMap T y.toAdd.2 + eightTwoTwoParity y • c at hs
  rw [hp] at hs
  have he := mixedSixteenLinearMap_injective T (add_right_cancel hs)
  have hf := congrArg (fun z : N => z.toAdd.1) h
  change eightTwoTwoScalar d * x.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b x.toAdd.2) =
    eightTwoTwoScalar d * y.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b y.toAdd.2) at hf
  rw [he] at hf
  have hfirst := congrArg (eightTwoTwoScalar d * ·) (add_right_cancel hf)
  rw [← mul_assoc, ← mul_assoc, eightTwoTwoScalar_sq, one_mul, one_mul] at hfirst
  exact Multiplicative.toAdd.injective (Prod.ext hfirst he)

/-- The coordinate automorphism of the mixed kernel. -/
noncomputable def eightTwoTwoFullAut (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    MulAut N :=
  MulEquiv.ofBijective
    ({ toFun := eightTwoTwoFullMap d b c T
       map_one' := by
         apply Multiplicative.toAdd.injective
         change (eightTwoTwoScalar d * 0 + eightTwoTwoQuadruple (mixedSixteenLinearRow b 0),
           mixedSixteenLinearMap T 0 + eightTwoTwoParity (1 : N) • c) = (0, 0)
         rw [show eightTwoTwoParity (1 : N) = 0 by decide +kernel]
         simp
       map_mul' := eightTwoTwoFullMap_mul d b c T } : N →* N)
    ⟨eightTwoTwoFullMap_injective d b c T, Finite.surjective_of_injective (eightTwoTwoFullMap_injective d b c T)⟩

theorem eightTwoTwoFullAut_apply (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N) :
    eightTwoTwoFullAut d b c T z = eightTwoTwoFullMap d b c T z := rfl

@[simp] theorem eightTwoTwoFullAut_parity (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N) :
    eightTwoTwoParity (eightTwoTwoFullAut d b c T z) = eightTwoTwoParity z :=
  fullMap_parity d b c T z

theorem eightTwoTwoFullAut_first (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N) :
    (eightTwoTwoFullAut d b c T z).toAdd.1 =
      eightTwoTwoScalar d * z.toAdd.1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b z.toAdd.2) :=
  rfl

theorem eightTwoTwoFullAut_second (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) (z : N) :
    (eightTwoTwoFullAut d b c T z).toAdd.2 =
      mixedSixteenLinearMap T z.toAdd.2 + eightTwoTwoParity z • c :=
  rfl

theorem eightTwoTwoFullAut_mul_second (d₁ d₂ : Fin 4) (b₁ b₂ c₁ c₂ : W)
    (T₁ T₂ : MixedSixteenTwoPlaneBasis) (z : N) :
    ((eightTwoTwoFullAut d₁ b₁ c₁ T₁ * eightTwoTwoFullAut d₂ b₂ c₂ T₂) z).toAdd.2 =
      mixedSixteenLinearMap T₁ (mixedSixteenLinearMap T₂ z.toAdd.2) +
        eightTwoTwoParity z • (mixedSixteenLinearMap T₁ c₂ + c₁) := by
  rw [MulAut.mul_apply, eightTwoTwoFullAut_second, eightTwoTwoFullAut_parity,
    eightTwoTwoFullAut_second, mixedSixteenLinearMap_add, mixedSixteenLinearMap_smul, smul_add, add_assoc]

private def eightGenerator : N := Multiplicative.ofAdd (1, 0)
private def planeGenerator (i : Fin 2) : N := Multiplicative.ofAdd (0, Pi.single i 1)

private theorem generator_word : ∀ z : N,
    eightGenerator ^ z.toAdd.1.val * planeGenerator 0 ^ (z.toAdd.2 0).val * planeGenerator 1 ^ (z.toAdd.2 1).val = z := by
  decide +kernel

private theorem odd_generator_image : ∀ x : N, x ^ 4 ≠ 1 →
    x.toAdd.1 = eightTwoTwoScalar (Fin.ofNat 4 (x.toAdd.1.val / 2)) ∧ x ^ 4 = eightGenerator ^ 4 := by
  decide +kernel

private theorem even_generator_image : ∀ x : N, x ^ 2 = 1 →
    x.toAdd.1 = eightTwoTwoQuadruple ((x.toAdd.1.val / 4 : ℕ) : ZMod 2) := by
  decide +kernel

private theorem trivial_second_of_involution : ∀ x : N, x ^ 2 = 1 → x.toAdd.2 = 0 →
    x = 1 ∨ x = eightGenerator ^ 4 := by
  decide +kernel

private theorem fullAut_apply_g (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    eightTwoTwoFullAut d b c T eightGenerator = Multiplicative.ofAdd (eightTwoTwoScalar d, c) := by
  apply Multiplicative.toAdd.injective
  change (eightTwoTwoScalar d * 1 + eightTwoTwoQuadruple (mixedSixteenLinearRow b 0),
    mixedSixteenLinearMap T 0 + eightTwoTwoParity eightGenerator • c) = _
  rw [show eightTwoTwoParity eightGenerator = 1 by decide +kernel]
  simp

private theorem fullAut_apply_v_zero (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    eightTwoTwoFullAut d b c T (planeGenerator 0) = Multiplicative.ofAdd (eightTwoTwoQuadruple (b 0), T.val.1) := by
  apply Multiplicative.toAdd.injective
  change (eightTwoTwoScalar d * 0 + eightTwoTwoQuadruple (mixedSixteenLinearRow b (Pi.single 0 1)),
    mixedSixteenLinearMap T (Pi.single 0 1) + eightTwoTwoParity (planeGenerator 0) • c) = _
  rw [show eightTwoTwoParity (planeGenerator 0) = 0 by decide +kernel]
  simp [mixedSixteenLinearRow, mixedSixteenLinearMap]

private theorem fullAut_apply_v_one (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis) :
    eightTwoTwoFullAut d b c T (planeGenerator 1) = Multiplicative.ofAdd (eightTwoTwoQuadruple (b 1), T.val.2) := by
  apply Multiplicative.toAdd.injective
  change (eightTwoTwoScalar d * 0 + eightTwoTwoQuadruple (mixedSixteenLinearRow b (Pi.single 1 1)),
    mixedSixteenLinearMap T (Pi.single 1 1) + eightTwoTwoParity (planeGenerator 1) • c) = _
  rw [show eightTwoTwoParity (planeGenerator 1) = 0 by decide +kernel]
  simp [mixedSixteenLinearRow, mixedSixteenLinearMap]

/-- An automorphism is determined by the three coordinate generators. -/
theorem eightTwoTwoAut_ext (α β : MulAut N)
    (h₀ : α (Multiplicative.ofAdd (1, 0)) = β (Multiplicative.ofAdd (1, 0)))
    (h₁ : α (Multiplicative.ofAdd (0, Pi.single 0 1)) = β (Multiplicative.ofAdd (0, Pi.single 0 1)))
    (h₂ : α (Multiplicative.ofAdd (0, Pi.single 1 1)) = β (Multiplicative.ofAdd (0, Pi.single 1 1))) :
    α = β := by
  change α eightGenerator = β eightGenerator at h₀
  change α (planeGenerator 0) = β (planeGenerator 0) at h₁
  change α (planeGenerator 1) = β (planeGenerator 1) at h₂
  apply MulEquiv.ext
  intro z
  rw [← generator_word z]
  simp only [map_mul, map_pow, h₀, h₁, h₂]

/-- Every automorphism of the mixed kernel has the prescribed coordinate form. -/
theorem eight_two_two_automorphism_coordinates (α : MulAut N) :
    ∃ (d : Fin 4) (b c : W) (T : MixedSixteenTwoPlaneBasis), α = eightTwoTwoFullAut d b c T := by
  have hg : (α eightGenerator) ^ 4 ≠ 1 := by
    intro h
    apply (by decide +kernel : eightGenerator ^ 4 ≠ 1)
    apply α.injective
    rwa [map_pow, map_one]
  have hg₂ : α (eightGenerator ^ 4) = eightGenerator ^ 4 := (map_pow α eightGenerator 4).trans (odd_generator_image _ hg).2
  have hv (i : Fin 2) : (α (planeGenerator i)) ^ 2 = 1 := by
    rw [← map_pow, (by decide +kernel : ∀ j : Fin 2, planeGenerator j ^ 2 = 1) i, map_one]
  have hvn (i : Fin 2) : (α (planeGenerator i)).toAdd.2 ≠ 0 := by
    intro h
    rcases trivial_second_of_involution _ (hv i) h with he | he
    · exact (by decide +kernel : ∀ j : Fin 2, planeGenerator j ≠ 1) i (α.injective (he.trans (map_one α).symm))
    · exact (by decide +kernel : ∀ j : Fin 2, planeGenerator j ≠ eightGenerator ^ 4) i (α.injective (he.trans hg₂.symm))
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
    · exact (by decide +kernel : w ≠ eightGenerator ^ 4) (α.injective (he.trans hg₂.symm))
  let T : MixedSixteenTwoPlaneBasis :=
    ⟨((α (planeGenerator 0)).toAdd.2, (α (planeGenerator 1)).toAdd.2), hvn 0, hvn 1, hvne⟩
  let d : Fin 4 := Fin.ofNat 4 ((α eightGenerator).toAdd.1.val / 2)
  let b (i : Fin 2) : ZMod 2 := ((α (planeGenerator i)).toAdd.1.val / 4 : ℕ)
  let c := (α eightGenerator).toAdd.2
  let β := eightTwoTwoFullAut d b c T
  have heqg : β eightGenerator = α eightGenerator := by
    rw [fullAut_apply_g]
    exact Multiplicative.toAdd.injective (Prod.ext (odd_generator_image _ hg).1.symm rfl)
  have heq₀ : β (planeGenerator 0) = α (planeGenerator 0) := by
    rw [fullAut_apply_v_zero]
    exact Multiplicative.toAdd.injective (Prod.ext (even_generator_image _ (hv 0)).symm rfl)
  have heq₁ : β (planeGenerator 1) = α (planeGenerator 1) := by
    rw [fullAut_apply_v_one]
    exact Multiplicative.toAdd.injective (Prod.ext (even_generator_image _ (hv 1)).symm rfl)
  refine ⟨d, b, c, T, (MulEquiv.ext fun z => ?_).symm⟩
  let w := eightGenerator ^ z.toAdd.1.val * planeGenerator 0 ^ (z.toAdd.2 0).val * planeGenerator 1 ^ (z.toAdd.2 1).val
  change β z = α z
  calc
    β z = β w := congrArg β (generator_word z).symm
    _ = α w := by
      dsimp only [w]
      simp only [map_mul, map_pow, heqg, heq₀, heq₁]
    _ = α z := congrArg α (generator_word z)

end Erdos1160

/-- info: 'Erdos1160.eight_two_two_automorphism_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eight_two_two_automorphism_coordinates
