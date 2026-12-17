module

public import Erdos1160.FixedFreeCubeOrderSixteen
public import Erdos1160.OddAbelianInvolution
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace Erdos1160

local notation "rotationThree" => (DihedralGroup.r (1 : ZMod 3))
local notation "reflectionThree" => (DihedralGroup.sr (0 : ZMod 3))

variable {N : Type*} [CommGroup N]

private theorem rotation_cube (ψ : DihedralGroup 3 →* MulAut N) :
    ψ rotationThree ^ 3 = 1 := by
  rw [← map_pow, show rotationThree ^ 3 = 1 by decide, map_one]

private theorem reflection_involutive (ψ : DihedralGroup 3 →* MulAut N) :
    Function.Involutive (ψ reflectionThree) := by
  intro x
  have h := congrArg ψ (show reflectionThree * reflectionThree = 1 by decide)
  rw [map_mul, map_one] at h
  exact DFunLike.congr_fun h x

private theorem reflection_rotation (ψ : DihedralGroup 3 →* MulAut N) (x : N) :
    ψ reflectionThree (ψ rotationThree x) =
      ψ rotationThree (ψ rotationThree (ψ reflectionThree x)) := by
  have h := congrArg ψ (show reflectionThree * rotationThree =
      rotationThree * (rotationThree * reflectionThree) by decide)
  simp only [map_mul] at h
  exact DFunLike.congr_fun h x

variable [Finite N]

/-- Multiplying an element fixed by the reflection with the rotated image
of a second fixed element gives coordinates for an abelian kernel. -/
@[no_expose] noncomputable def fixedFreeDihedralCoordinates (ψ : DihedralGroup 3 →* MulAut N)
    (hf : ∀ x : N, ψ rotationThree x = x → x = 1) :
    involutionFixedSubgroup (ψ reflectionThree) × involutionFixedSubgroup (ψ reflectionThree) ≃* N := by
  let t := ψ reflectionThree
  let f := ψ rotationThree
  let F := involutionFixedSubgroup t
  let m : F × F →* N :=
    { toFun := fun z => (z.1 : N) * f (z.2 : N)
      map_one' := by simp
      map_mul' := fun a b => by
        change ((a.1 : N) * (b.1 : N)) * f ((a.2 : N) * (b.2 : N)) =
          ((a.1 : N) * f (a.2 : N)) * ((b.1 : N) * f (b.2 : N))
        rw [map_mul, mul_mul_mul_comm] }
  have hm : Function.Injective m := (injective_iff_map_eq_one m).mpr (by
    rintro ⟨a, b⟩ hz
    change (a : N) * f b = 1 at hz
    have ht := congrArg t hz
    rw [map_mul, map_one] at ht
    change t (a : N) * ψ reflectionThree (ψ rotationThree b) = 1 at ht
    rw [reflection_rotation, show t (a : N) = a from a.property,
      show ψ reflectionThree (b : N) = b from b.property] at ht
    have hb : (b : N) = 1 := hf _ (f.injective (mul_left_cancel (ht.trans hz.symm)))
    have ha : (a : N) = 1 := by simpa only [hb, map_one, mul_one] using hz
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb))
  let D : N →* N :=
    { toFun := fun x => f x * (f (f x))⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul, mul_inv_rev]; ac_rfl }
  have hD : Function.Injective D := (injective_iff_map_eq_one D).mpr (by
    intro x hx
    change f x * (f (f x))⁻¹ = 1 at hx
    exact hf _ ((f.injective (mul_inv_eq_one.mp hx)).symm))
  have hs : Function.Surjective m := by
    intro z
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hD z
    have hfix (y : N) : y * t y ∈ F := by
      change t (y * t y) = y * t y
      rw [map_mul, reflection_involutive ψ, mul_comm]
    let u : F := ⟨x * t x, hfix x⟩
    let v : F := ⟨f x * t (f x), hfix (f x)⟩
    refine ⟨(v * u, u), ?_⟩
    change (v : N) * (u : N) * f u = z
    have hu : (u : N) * f u = (f (f u))⁻¹ := eq_inv_of_mul_eq_one_left
      (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube f (rotation_cube ψ) hf u)
    rw [mul_assoc, hu, ← hx]
    change (f x * ψ reflectionThree (ψ rotationThree x)) * (f (f (x * t x)))⁻¹ =
      f x * (f (f x))⁻¹
    rw [reflection_rotation, map_mul, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  exact MulEquiv.ofBijective m ⟨hm, hs⟩

@[simp]
theorem fixedFreeDihedralCoordinates_apply (ψ : DihedralGroup 3 →* MulAut N)
    (hf : ∀ x : N, ψ rotationThree x = x → x = 1)
    (z : involutionFixedSubgroup (ψ reflectionThree) × involutionFixedSubgroup (ψ reflectionThree)) :
    fixedFreeDihedralCoordinates ψ hf z = (z.1 : N) * ψ rotationThree z.2 := by
  unfold fixedFreeDihedralCoordinates
  rfl

/-- If the abelian kernel has order sixteen, the reflection fixes four elements. -/
theorem card_reflection_fixed_of_order_sixteen (hN : Nat.card N = 16)
    (ψ : DihedralGroup 3 →* MulAut N) (hf : ∀ x : N, ψ rotationThree x = x → x = 1) :
    Nat.card (involutionFixedSubgroup (ψ reflectionThree)) = 4 := by
  apply Nat.pow_left_injective (n := 2) (by decide)
  change Nat.card (involutionFixedSubgroup (ψ reflectionThree)) ^ 2 = 16
  rw [pow_two, ← Nat.card_prod]
  exact (Nat.card_congr (fixedFreeDihedralCoordinates ψ hf).toEquiv).trans hN

private theorem coordinates_rotation (ψ : DihedralGroup 3 →* MulAut N)
    (hf : ∀ x : N, ψ rotationThree x = x → x = 1)
    (z : involutionFixedSubgroup (ψ reflectionThree) × involutionFixedSubgroup (ψ reflectionThree)) :
    ψ rotationThree (fixedFreeDihedralCoordinates ψ hf z) =
      fixedFreeDihedralCoordinates ψ hf (z.2⁻¹, z.1 * z.2⁻¹) := by
  simp only [fixedFreeDihedralCoordinates_apply, map_mul, map_inv, Subgroup.coe_inv,
    Subgroup.coe_mul]
  have h := eq_inv_of_mul_eq_one_right
    (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube (ψ rotationThree)
      (rotation_cube ψ) hf z.2)
  rw [h, mul_inv_rev]
  simp only [mul_comm, mul_left_comm]

private theorem coordinates_reflection (ψ : DihedralGroup 3 →* MulAut N)
    (hf : ∀ x : N, ψ rotationThree x = x → x = 1)
    (z : involutionFixedSubgroup (ψ reflectionThree) × involutionFixedSubgroup (ψ reflectionThree)) :
    ψ reflectionThree (fixedFreeDihedralCoordinates ψ hf z) =
      fixedFreeDihedralCoordinates ψ hf (z.1 * z.2⁻¹, z.2⁻¹) := by
  simp only [fixedFreeDihedralCoordinates_apply, map_mul, map_inv, Subgroup.coe_inv,
    Subgroup.coe_mul, reflection_rotation]
  rw [show ψ reflectionThree (z.1 : N) = z.1 from z.1.property,
    show ψ reflectionThree (z.2 : N) = z.2 from z.2.property]
  have h := eq_inv_of_mul_eq_one_right
    (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube (ψ rotationThree)
      (rotation_cube ψ) hf z.2)
  rw [h, mul_inv_rev]
  simp only [mul_assoc, mul_comm]

/-- For an abelian kernel with fixed-point-free rotation, the isomorphism
class of the subgroup fixed by the reflection determines the semidirect
product up to isomorphism. -/
theorem nonempty_mulEquiv_of_reflection_fixed_mulEquiv {M : Type*} [CommGroup M] [Finite M]
    (ψ : DihedralGroup 3 →* MulAut N) (χ : DihedralGroup 3 →* MulAut M)
    (hf : ∀ x : N, ψ rotationThree x = x → x = 1)
    (hg : ∀ x : M, χ rotationThree x = x → x = 1)
    (v : involutionFixedSubgroup (ψ reflectionThree) ≃*
      involutionFixedSubgroup (χ reflectionThree)) :
    Nonempty (N ⋊[ψ] DihedralGroup 3 ≃* M ⋊[χ] DihedralGroup 3) := by
  let c := fixedFreeDihedralCoordinates ψ hf
  let d := fixedFreeDihedralCoordinates χ hg
  let w := v.prodCongr v
  let e := c.symm.trans (w.trans d)
  have hcoord (z : involutionFixedSubgroup (ψ reflectionThree) ×
      involutionFixedSubgroup (ψ reflectionThree)) : e (c z) = d (w z) := by simp [e]
  have hrot (x : N) : e (ψ rotationThree x) = χ rotationThree (e x) := by
    obtain ⟨z, rfl⟩ := c.surjective x
    calc
      e (ψ rotationThree (c z)) = e (c (z.2⁻¹, z.1 * z.2⁻¹)) :=
        congrArg e (coordinates_rotation ψ hf z)
      _ = d (w (z.2⁻¹, z.1 * z.2⁻¹)) := hcoord _
      _ = d ((w z).2⁻¹, (w z).1 * (w z).2⁻¹) := congrArg d
        (Prod.ext (map_inv v _) (by
          change v (z.1 * z.2⁻¹) = v z.1 * (v z.2)⁻¹
          rw [map_mul, map_inv]))
      _ = χ rotationThree (d (w z)) := (coordinates_rotation χ hg (w z)).symm
      _ = χ rotationThree (e (c z)) := congrArg (χ rotationThree) (hcoord z).symm
  have href (x : N) : e (ψ reflectionThree x) = χ reflectionThree (e x) := by
    obtain ⟨z, rfl⟩ := c.surjective x
    calc
      e (ψ reflectionThree (c z)) = e (c (z.1 * z.2⁻¹, z.2⁻¹)) :=
        congrArg e (coordinates_reflection ψ hf z)
      _ = d (w (z.1 * z.2⁻¹, z.2⁻¹)) := hcoord _
      _ = d ((w z).1 * (w z).2⁻¹, (w z).2⁻¹) := congrArg d
        (Prod.ext (by
          change v (z.1 * z.2⁻¹) = v z.1 * (v z.2)⁻¹
          rw [map_mul, map_inv]) (map_inv v _))
      _ = χ reflectionThree (d (w z)) := (coordinates_reflection χ hg (w z)).symm
      _ = χ reflectionThree (e (c z)) := congrArg (χ reflectionThree) (hcoord z).symm
  have hrotpow (n : ℕ) (x : N) :
      e (ψ (rotationThree ^ n) x) = χ (rotationThree ^ n) (e x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', map_mul, MulAut.mul_apply]
      rw [hrot, ih]
  refine ⟨SemidirectProduct.congr e (MulEquiv.refl _) (fun q => ?_)⟩
  ext x
  change e (ψ q x) = χ q (e x)
  cases q with
  | r i =>
    have hi : rotationThree ^ i.val = .r i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [← hi, hrotpow]
  | sr i =>
    have hi : reflectionThree * rotationThree ^ i.val = .sr i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val,
        DihedralGroup.sr_mul_r, zero_add]
    rw [← hi]
    simp only [map_mul, MulAut.mul_apply, href, hrotpow]

end Erdos1160

/-- info: 'Erdos1160.card_reflection_fixed_of_order_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_reflection_fixed_of_order_sixteen

/-- info: 'Erdos1160.nonempty_mulEquiv_of_reflection_fixed_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonempty_mulEquiv_of_reflection_fixed_mulEquiv
