module

public import Erdos1160.SixteenTwoTwoFirstReferenceAbelianModel
public import Erdos1160.SixteenTwoTwoFirstSylowCoordinates

/-!
# Generator images for the abelian reference

The cyclic-thirty-two generator has an odd high coordinate. The two short
generators have high coordinates zero or sixteen. Their binary columns
describe the induced action modulo the high involution.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local notation "A" => SixteenTwoTwoFirstModel
local notation "V" => SixteenTwoTwoFirstLow
local notation "B" => Multiplicative V
local notation "par" => sixteenTwoTwoFirstParity

/-- The two coordinates of an element of the abelian reference. -/
def sixteenTwoTwoFirstElement (u : ZMod 32) (v : V) : A := Multiplicative.ofAdd (u, v)

/-- The odd high coordinate indexed by its half-coordinate. -/
def sixteenTwoTwoFirstOdd (s : Fin 16) : ZMod 32 := ((2 * s.val + 1 : ℕ) : ZMod 32)

/-- The high coordinate of a square-one element. -/
def sixteenTwoTwoFirstHeight (a : ZMod 2) : ZMod 32 := ((16 * a.val : ℕ) : ZMod 32)

local notation "elt" => sixteenTwoTwoFirstElement
local notation "odd" => sixteenTwoTwoFirstOdd
local notation "ht" => sixteenTwoTwoFirstHeight
local notation "x" => elt 1 0
local notation "y" => elt 0 (1, 0)
local notation "z" => elt 0 (0, 1)

private theorem reference_word : ∀ (u : ZMod 32) (v : V),
    elt u v = x ^ u.val * (y ^ v.1.val * z ^ v.2.val) := by
  decide +kernel

private theorem odd_of_pow_sixteen_ne_one : ∀ (u : ZMod 32) (v : V), elt u v ^ 16 ≠ 1 →
    odd (Fin.ofNat 16 (u.val / 2)) = u := by
  decide +kernel

private theorem height_of_square_one : ∀ (u : ZMod 32) (v : V), elt u v ^ 2 = 1 →
    ht (↑(u.val / 16) : ZMod 2) = u := by
  decide +kernel

/-- The data needed to read the generator images. -/
structure SixteenTwoTwoFirstAutCoordinates (α : MulAut A) where
  high : Fin 16
  column : V
  row : V
  shortZero : V
  shortOne : V
  image_high : α x = elt (odd high) column
  image_short_zero : α y = elt (ht row.1) shortZero
  image_short_one : α z = elt (ht row.2) shortOne

/-- Every automorphism has the prescribed generator images. -/
@[no_expose] def sixteenTwoTwoFirst_aut_coordinates (α : MulAut A) :
    SixteenTwoTwoFirstAutCoordinates α := by
  let a := α x
  let b := α y
  let c := α z
  have hpow : a ^ 16 ≠ 1 := by
    intro h
    have h₀ : x ^ 16 ≠ 1 := by decide +kernel
    apply h₀
    apply α.injective
    rw [map_pow, map_one]
    exact h
  have hb : b ^ 2 = 1 := by
    change α y ^ 2 = 1
    rw [← map_pow, show y ^ 2 = 1 by decide +kernel, map_one]
  have hc : c ^ 2 = 1 := by
    change α z ^ 2 = 1
    rw [← map_pow, show z ^ 2 = 1 by decide +kernel, map_one]
  refine ⟨Fin.ofNat 16 (a.toAdd.1.val / 2), a.toAdd.2,
    (↑(b.toAdd.1.val / 16), ↑(c.toAdd.1.val / 16)), b.toAdd.2, c.toAdd.2, ?_, ?_, ?_⟩
  · exact congrArg (fun u => elt u a.toAdd.2) (odd_of_pow_sixteen_ne_one _ _ hpow).symm
  · exact congrArg (fun u => elt u b.toAdd.2) (height_of_square_one _ _ hb).symm
  · exact congrArg (fun u => elt u c.toAdd.2) (height_of_square_one _ _ hc).symm

/-- Agreement on the three cyclic generators implies agreement everywhere. -/
theorem sixteenTwoTwoFirst_aut_ext (α β : MulAut A)
    (hx : α x = β x) (hy : α y = β y) (hz : α z = β z) : α = β := by
  apply MulEquiv.ext
  intro g
  have hg : g = x ^ g.toAdd.1.val * (y ^ g.toAdd.2.1.val * z ^ g.toAdd.2.2.val) :=
    reference_word g.toAdd.1 g.toAdd.2
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  simp only [map_mul, map_pow, hx, hy, hz]

private theorem high_word : ∀ (s : Fin 16) (p : V) (u : ZMod 32),
    elt (odd s) p ^ u.val = elt (odd s * u) (par u • p) := by
  decide +kernel

private theorem low_word : ∀ (a q b c : V),
    elt (ht a.1) b ^ q.1.val * elt (ht a.2) c ^ q.2.val =
      elt (ht (sixteenTwoTwoFirstDot a q)) (q.1 • b + q.2 • c) := by
  decide +kernel

/-- The value of an automorphism in the direct product coordinates. -/
theorem sixteenTwoTwoFirst_aut_apply (α : MulAut A) (a : SixteenTwoTwoFirstAutCoordinates α)
    (u : ZMod 32) (v : V) :
    α (elt u v) = elt (odd a.high * u + ht (sixteenTwoTwoFirstDot a.row v))
      (par u • a.column + (v.1 • a.shortZero + v.2 • a.shortOne)) := by
  calc
    _ = elt (odd a.high * u) (par u • a.column) *
        elt (ht (sixteenTwoTwoFirstDot a.row v)) (v.1 • a.shortZero + v.2 • a.shortOne) := by
      rw [reference_word u v]
      simp only [map_mul, map_pow, a.image_high, a.image_short_zero, a.image_short_one,
        high_word, low_word]
    _ = _ := rfl

private theorem parity_image : ∀ (s : Fin 16) (u : ZMod 32) (a : ZMod 2),
    par (odd s * u + ht a) = par u := by
  decide +kernel

/-- All automorphisms preserve the parity defining the mark. -/
theorem sixteenTwoTwoFirst_aut_preserves_mark (α : MulAut A) :
    sixteenTwoTwoFirstMark.map α.toMonoidHom = sixteenTwoTwoFirstMark := by
  ext g
  rw [Subgroup.mem_map_equiv, mem_sixteenTwoTwoFirstMark_iff, mem_sixteenTwoTwoFirstMark_iff]
  let a := sixteenTwoTwoFirst_aut_coordinates α.symm
  change par ((α.symm (elt g.toAdd.1 g.toAdd.2)).toAdd.1) = 0 ↔ par g.toAdd.1 = 0
  rw [sixteenTwoTwoFirst_aut_apply _ a]
  change par (odd a.high * g.toAdd.1 + ht (sixteenTwoTwoFirstDot a.row g.toAdd.2)) = 0 ↔ _
  rw [parity_image]

private def includeLow : B →* A where
  toFun v := elt 0 v.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

private def projectLow : A →* B where
  toFun a := Multiplicative.ofAdd a.toAdd.2
  map_one' := rfl
  map_mul' _ _ := rfl

private def lowMap (α : MulAut A) : B →* B :=
  projectLow.comp (α.toMonoidHom.comp includeLow)

private theorem lowMap_apply (α : MulAut A) (a : SixteenTwoTwoFirstAutCoordinates α) (v : V) :
    (lowMap α (Multiplicative.ofAdd v)).toAdd = v.1 • a.shortZero + v.2 • a.shortOne := by
  have h := congrArg (fun g : A => g.toAdd.2) (sixteenTwoTwoFirst_aut_apply α a 0 v)
  change (α (elt 0 v)).toAdd.2 = _
  change (α (elt 0 v)).toAdd.2 =
    par (0 : ZMod 32) • a.column + (v.1 • a.shortZero + v.2 • a.shortOne) at h
  simpa only [map_zero, zero_smul, zero_add] using h

private theorem parity_height : ∀ e : ZMod 2, par (ht e) = 0 := by
  decide +kernel

private theorem lowMap_mul (α β : MulAut A) (v : B) :
    lowMap (α * β) v = lowMap α (lowMap β v) := by
  let d := β (includeLow v)
  have hd : d ^ 2 = 1 := by
    change β (includeLow v) ^ 2 = 1
    have hv := (by decide +kernel : ∀ q : B, q ^ 2 = 1) v
    rw [← map_pow, ← map_pow, hv, map_one, map_one]
  let e : ZMod 2 := ↑(d.toAdd.1.val / 16)
  have he : ht e = d.toAdd.1 := height_of_square_one _ _ hd
  let a := sixteenTwoTwoFirst_aut_coordinates α
  apply Multiplicative.toAdd.injective
  change (α (elt d.toAdd.1 d.toAdd.2)).toAdd.2 =
    (lowMap α (Multiplicative.ofAdd d.toAdd.2)).toAdd
  rw [← he, sixteenTwoTwoFirst_aut_apply α a, lowMap_apply α a]
  change par (ht e) • a.column + (d.toAdd.2.1 • a.shortZero + d.toAdd.2.2 • a.shortOne) = _
  rw [parity_height, zero_smul, zero_add]

private theorem lowMap_one (v : B) : lowMap (1 : MulAut A) v = v := rfl

private def lowAut (α : MulAut A) : MulAut B where
  toFun := lowMap α
  invFun := lowMap α⁻¹
  left_inv v := by rw [← lowMap_mul, inv_mul_cancel, lowMap_one]
  right_inv v := by rw [← lowMap_mul, mul_inv_cancel, lowMap_one]
  map_mul' := map_mul (lowMap α)

/-- The induced action on the binary part of the involution subgroup. -/
@[no_expose] def sixteenTwoTwoFirstLowAction : MulAut A →* MulAut B where
  toFun := lowAut
  map_one' := by exact MulEquiv.ext lowMap_one
  map_mul' α β := MulEquiv.ext (lowMap_mul α β)

/-- The binary image of either short generator is read from the induced action. -/
theorem sixteenTwoTwoFirstLowAction_apply (α : MulAut A) (a : SixteenTwoTwoFirstAutCoordinates α)
    (v : V) : (sixteenTwoTwoFirstLowAction α (Multiplicative.ofAdd v)).toAdd =
      v.1 • a.shortZero + v.2 • a.shortOne :=
  lowMap_apply α a v

/-- A binary automorphism lifts by acting trivially on the cyclic coordinate. -/
def sixteenTwoTwoFirstLiftLow (α : MulAut B) : MulAut A where
  toFun a := elt a.toAdd.1 (α (Multiplicative.ofAdd a.toAdd.2)).toAdd
  invFun a := elt a.toAdd.1 (α.symm (Multiplicative.ofAdd a.toAdd.2)).toAdd
  left_inv a := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext rfl (congrArg Multiplicative.toAdd (α.symm_apply_apply _))
  right_inv a := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext rfl (congrArg Multiplicative.toAdd (α.apply_symm_apply _))
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext rfl (congrArg Multiplicative.toAdd (map_mul α _ _))

/-- Reduction to the binary action recovers the chosen lift. -/
theorem sixteenTwoTwoFirstLowAction_lift (α : MulAut B) :
    sixteenTwoTwoFirstLowAction (sixteenTwoTwoFirstLiftLow α) = α := by
  apply MulEquiv.ext
  intro v
  rfl

end Erdos1160
