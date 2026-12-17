module

public import Erdos1160.SixteenTwoTwoSecondReferenceOuterBudget
public import Erdos1160.SixteenTwoTwoShearOuterCoordinates

import all Erdos1160.SixteenTwoTwoMarkedReferences
import Erdos1160.HigmanGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Automorphism coordinates for the shear reference

The cyclic generator has odd first coordinate under every automorphism.
The two other generator images have first coordinate zero or sixteen.
Inner conjugation changes the heights of the cyclic and complement images.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The reference with a shear on the marked subgroup. -/
abbrev SixteenTwoTwoSecondReference := SixteenTwoTwoReferenceGroup 1

/-- Coordinates in the explicit shear semidirect product. -/
def sixteenTwoTwoSecondElement (u : ZMod 32) (v w : ZMod 2) : SixteenTwoTwoSecondReference :=
  ⟨Multiplicative.ofAdd (u, v), Multiplicative.ofAdd w⟩

local notation "H" => SixteenTwoTwoSecondReference
local notation "elt" => sixteenTwoTwoSecondElement
local notation "x" => elt 1 0 0
local notation "y" => elt 0 1 0
local notation "z" => elt 0 0 1

/-- The odd first coordinates in the shear reference. -/
noncomputable def sixteenTwoTwoShearOdd (s : Fin 16) : ZMod 32 :=
  ((2 * s.val + 1 : ℕ) : ZMod 32)

/-- An involution's first coordinate in the shear reference. -/
noncomputable def sixteenTwoTwoShearHeight (e : ZMod 2) : ZMod 32 :=
  ((16 * e.val : ℕ) : ZMod 32)

local notation "odd" => sixteenTwoTwoShearOdd
local notation "height" => sixteenTwoTwoShearHeight

private theorem reference_word : ∀ (u : ZMod 32) (v w : ZMod 2),
    elt u v w = x ^ u.val * (y ^ v.val * z ^ w.val) := by
  decide +kernel

private theorem reference_generators_do_not_commute : x * z ≠ z * x := by
  decide +kernel

private theorem central_generator_mem_center : y ∈ Subgroup.center H := by
  exact (inl_mem_center_iff 1 (Multiplicative.ofAdd (0, 1, 0))).mpr (Or.inr rfl)

private theorem image_central_generator_mem_center (α : MulAut H) : α y ∈ Subgroup.center H := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨h, rfl⟩ := α.surjective g
  rw [← map_mul, ← map_mul]
  exact congrArg α (Subgroup.mem_center_iff.mp central_generator_mem_center h)

/-- The three generator images determine a shear reference automorphism. -/
theorem sixteenTwoTwoSecond_aut_ext (α β : MulAut H)
    (hx : α x = β x) (hy : α y = β y) (hz : α z = β z) :
    α = β := by
  apply MulEquiv.ext
  intro g
  have hg : g = x ^ g.left.toAdd.1.val * (y ^ g.left.toAdd.2.val * z ^ g.right.toAdd.val) :=
    reference_word g.left.toAdd.1 g.left.toAdd.2 g.right.toAdd
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  simp only [map_mul, map_pow, hx, hy, hz]

private theorem oddCoordinate_of_pow_sixteen_ne_one :
    ∀ (u : ZMod 32) (v w : ZMod 2), elt u v w ^ 16 ≠ 1 →
      odd (Fin.ofNat 16 (u.val / 2)) = u := by
  decide +kernel

private theorem odd_pow_sixteen : ∀ (s : Fin 16) (v w : ZMod 2),
    elt (odd s) v w ^ 16 = x ^ 16 := by
  decide +kernel

private theorem square_one_coordinate :
    ∀ (u : ZMod 32) (v w : ZMod 2), elt u v w ^ 2 = 1 →
      parity u = 0 ∧ height (↑(u.val / 16) : ZMod 2) = u := by
  decide +kernel

private theorem last_zero_of_commutes_with_high :
    ∀ (u : ZMod 32) (v w : ZMod 2), x * elt u v w = elt u v w * x → w = 0 := by
  decide +kernel

private theorem height_zero_element : elt (height 0) 0 0 = 1 := by
  decide +kernel

private theorem height_one_element : elt (height 1) 0 0 = x ^ 16 := by
  decide +kernel

/-- The three images of a shear reference automorphism in generator coordinates. -/
structure SixteenTwoTwoSecondAutCoordinates (α : MulAut H) where
  high : Fin 16
  highMiddle : ZMod 2
  highLast : ZMod 2
  centerHeight : ZMod 2
  lowHeight : ZMod 2
  lowMiddle : ZMod 2
  image_high : α x = elt (odd high) highMiddle highLast
  image_center : α y = elt (height centerHeight) 1 0
  image_low : α z = elt (height lowHeight) lowMiddle 1

/-- Every actual automorphism has the prescribed generator coordinates. -/
@[no_expose] noncomputable def sixteenTwoTwoSecond_aut_coordinates (α : MulAut H) :
    SixteenTwoTwoSecondAutCoordinates α := by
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
  let s := Fin.ofNat 16 (a.left.toAdd.1.val / 2)
  have hs := oddCoordinate_of_pow_sixteen_ne_one a.left.toAdd.1 a.left.toAdd.2 a.right.toAdd hpow
  have ha : α x = elt (odd s) a.left.toAdd.2 a.right.toAdd := by
    change elt a.left.toAdd.1 a.left.toAdd.2 a.right.toAdd = _
    exact congrArg (fun u => elt u a.left.toAdd.2 a.right.toAdd) hs.symm
  have hαpow : α (x ^ 16) = x ^ 16 := by
    rw [map_pow, ha, odd_pow_sixteen]
  have hsqb : b ^ 2 = 1 := by
    change α y ^ 2 = 1
    rw [← map_pow, show y ^ 2 = 1 by decide +kernel, map_one]
  let d : ZMod 2 := ↑(b.left.toAdd.1.val / 16)
  obtain ⟨_, hd⟩ := square_one_coordinate b.left.toAdd.1 b.left.toAdd.2 b.right.toAdd hsqb
  have hbLast : b.right.toAdd = 0 := last_zero_of_commutes_with_high
    b.left.toAdd.1 b.left.toAdd.2 b.right.toAdd
      (Subgroup.mem_center_iff.mp (image_central_generator_mem_center α) x)
  have hb : α y = elt (height d) b.left.toAdd.2 0 := by
    change elt b.left.toAdd.1 b.left.toAdd.2 b.right.toAdd = _
    exact congrArg₂ (fun u w => elt u b.left.toAdd.2 w) hd.symm hbLast
  have hbMiddle : b.left.toAdd.2 = 1 := by
    rcases Higman.zmod_two_cases b.left.toAdd.2 with h | h
    · exfalso
      rcases Higman.zmod_two_cases d with hd₀ | hd₁
      · have hb₀ : α y = 1 := by
          rw [hb, h, hd₀, height_zero_element]
        exact (by decide +kernel : y ≠ 1) (α.injective (hb₀.trans α.map_one.symm))
      · have hb₁ : α y = x ^ 16 := by
          rw [hb, h, hd₁, height_one_element]
        exact (by decide +kernel : y ≠ x ^ 16) (α.injective (hb₁.trans hαpow.symm))
    · exact h
  have hsqc : c ^ 2 = 1 := by
    change α z ^ 2 = 1
    rw [← map_pow, show z ^ 2 = 1 by decide +kernel, map_one]
  let e : ZMod 2 := ↑(c.left.toAdd.1.val / 16)
  obtain ⟨heven, he⟩ := square_one_coordinate c.left.toAdd.1 c.left.toAdd.2 c.right.toAdd hsqc
  have hcne : c ∉ Subgroup.center H := by
    intro h
    apply reference_generators_do_not_commute
    apply α.injective
    simpa only [map_mul] using Subgroup.mem_center_iff.mp h (α x)
  have hcLast : c.right.toAdd = 1 := by
    rcases Higman.zmod_two_cases c.right.toAdd with h | h
    · exfalso
      apply hcne
      have hcq : rightHom 1 c = 1 := by
        apply Multiplicative.toAdd.injective
        funext j
        exact heven
      rw [← inlData_fromEven_of_rightHom_eq_one 1 c hcq]
      exact (inl_mem_center_iff 1 (fromEven 1 c)).mpr (Or.inr h)
    · exact h
  have hc : α z = elt (height e) c.left.toAdd.2 1 := by
    change elt c.left.toAdd.1 c.left.toAdd.2 c.right.toAdd = _
    exact congrArg₂ (fun u w => elt u c.left.toAdd.2 w) he.symm hcLast
  refine ⟨s, a.left.toAdd.2, a.right.toAdd, d, e, c.left.toAdd.2, ha, ?_, hc⟩
  exact hb.trans (congrArg (fun v => elt (height d) v 0) hbMiddle)

private abbrev ImagePlane := Multiplicative (ZMod 16 × ZMod 2 × ZMod 2)

private noncomputable def reduceHeight : ZMod 32 →+* ZMod 16 :=
  ZMod.castHom (by decide : 16 ∣ 32) (ZMod 16)

private theorem complement_image_coordinates : ∀ (q : Multiplicative (ZMod 2))
    (u : ZMod 32) (v : ZMod 2),
    let p := (sixteenTwoTwoReferenceComplementAction 1 q (Multiplicative.ofAdd (u, v))).toAdd
    reduceHeight p.1 = reduceHeight u ∧ p.2 = v := by
  decide +kernel

private noncomputable def projection : H →* ImagePlane where
  toFun a := Multiplicative.ofAdd (reduceHeight a.left.toAdd.1, a.left.toAdd.2, a.right.toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (map_zero reduceHeight) rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    let c := (sixteenTwoTwoReferenceComplementAction 1 a.right b.left).toAdd
    have h := complement_image_coordinates a.right b.left.toAdd.1 b.left.toAdd.2
    change (reduceHeight (a.left.toAdd.1 + c.1), a.left.toAdd.2 + c.2,
      a.right.toAdd + b.right.toAdd) =
        (reduceHeight a.left.toAdd.1 + reduceHeight b.left.toAdd.1,
          a.left.toAdd.2 + b.left.toAdd.2, a.right.toAdd + b.right.toAdd)
    change reduceHeight c.1 = reduceHeight b.left.toAdd.1 ∧ c.2 = b.left.toAdd.2 at h
    rw [map_add, h.1, h.2]

private theorem projection_conj (a b : H) : projection (MulAut.conj a b) = projection b := by
  simp only [MulAut.conj_apply, map_mul, map_inv]
  rw [mul_comm (projection a) (projection b), mul_inv_cancel_right]

private theorem conj_central (a b : H) (hb : b ∈ Subgroup.center H) : MulAut.conj a b = b := by
  rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hb a, mul_inv_cancel_right]

private def unitIndex (s : Fin 16) : Fin 8 := Fin.ofNat 8 s.val

private def highLabel (a : ImagePlane) : Fin 8 × ZMod 2 × ZMod 2 :=
  (Fin.ofNat 8 (a.toAdd.1.val / 2), a.toAdd.2.1, a.toAdd.2.2)

private noncomputable def labelFromImages (a : ImagePlane) (b : ZMod 32) (c : ImagePlane) :
    SixteenTwoTwoShearOuterLabel :=
  ((highLabel a).1, (highLabel a).2.1, (highLabel a).2.2, ↑(b.val / 16), c.toAdd.2.1)

private noncomputable def autLabel (α : MulAut H) : SixteenTwoTwoShearOuterLabel :=
  labelFromImages (projection (α x)) (α y).left.toAdd.1 (projection (α z))

private theorem unitIndex_readback : ∀ s : Fin 16,
    Fin.ofNat 8 ((reduceHeight (odd s)).val / 2) = unitIndex s := by
  decide +kernel

private theorem height_readback : ∀ e : ZMod 2, (↑((height e).val / 16) : ZMod 2) = e := by
  decide +kernel

private theorem autLabel_coordinates (α : MulAut H) (a : SixteenTwoTwoSecondAutCoordinates α) :
    autLabel α = (unitIndex a.high, a.highMiddle, a.highLast, a.centerHeight, a.lowMiddle) := by
  unfold autLabel
  rw [a.image_high, a.image_center, a.image_low]
  exact Prod.ext (unitIndex_readback a.high)
    (Prod.ext rfl (Prod.ext rfl (Prod.ext (height_readback a.centerHeight) rfl)))

private theorem shear_conjugation_coordinates :
    ∀ (p q : ZMod 2) (u : ZMod 32) (v w : ZMod 2),
      MulAut.conj (elt (p.val : ZMod 32) 0 q) (elt u v w) =
        elt (u + height (q * parity u + p * w)) v w := by
  decide +kernel

private theorem parity_odd : ∀ s : Fin 16, parity (odd s) = 1 := by
  decide +kernel

private theorem parity_height : ∀ e : ZMod 2, parity (height e) = 0 := by
  decide +kernel

private theorem odd_eq_of_same_unit : ∀ s t : Fin 16, unitIndex s = unitIndex t →
    odd s = odd t + height ((↑(s.val / 8) : ZMod 2) - ↑(t.val / 8)) := by
  decide +kernel

private theorem height_toggle : ∀ a b : ZMod 2, height b + height (a - b) = height a := by
  decide +kernel

private abbrev InnerRange := (MulAut.conj : H →* MulAut H).range

/-- The outer automorphism group of the shear reference. -/
abbrev SixteenTwoTwoSecondOuter :=
  MulAut H ⧸ (MulAut.conj : H →* MulAut H).range

private theorem autLabel_eq_of_outer_eq (α β : MulAut H)
    (h : QuotientGroup.mk' InnerRange α = QuotientGroup.mk' InnerRange β) :
    autLabel α = autLabel β := by
  have hker : α * β⁻¹ ∈ InnerRange := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hker
  have hα : α = MulAut.conj a * β := by rw [ha, inv_mul_cancel_right]
  rw [hα]
  simp only [autLabel, MulAut.mul_apply, projection_conj,
    conj_central a (β y) (image_central_generator_mem_center β)]

private theorem outer_eq_of_autLabel_eq (α β : MulAut H) (h : autLabel α = autLabel β) :
    QuotientGroup.mk' InnerRange α = QuotientGroup.mk' InnerRange β := by
  let a := sixteenTwoTwoSecond_aut_coordinates α
  let b := sixteenTwoTwoSecond_aut_coordinates β
  rw [autLabel_coordinates α a, autLabel_coordinates β b] at h
  have hs : unitIndex a.high = unitIndex b.high := congrArg Prod.fst h
  have ht : a.highMiddle = b.highMiddle := congrArg (fun p : SixteenTwoTwoShearOuterLabel => p.2.1) h
  have hw : a.highLast = b.highLast := congrArg (fun p : SixteenTwoTwoShearOuterLabel => p.2.2.1) h
  have hd : a.centerHeight = b.centerHeight :=
    congrArg (fun p : SixteenTwoTwoShearOuterLabel => p.2.2.2.1) h
  have hf : a.lowMiddle = b.lowMiddle := congrArg (fun p : SixteenTwoTwoShearOuterLabel => p.2.2.2.2) h
  let d : ZMod 2 := (↑(a.high.val / 8) : ZMod 2) - ↑(b.high.val / 8)
  let p := a.lowHeight - b.lowHeight
  let q := d - p * b.highLast
  let g := elt (p.val : ZMod 32) 0 q
  have hg : α = MulAut.conj g * β := by
    apply sixteenTwoTwoSecond_aut_ext
    · change α x = MulAut.conj g (β x)
      rw [a.image_high, b.image_high, ht, hw, shear_conjugation_coordinates, parity_odd]
      have hq : q * 1 + p * b.highLast = d := by
        dsimp [q]
        ring
      rw [hq, ← odd_eq_of_same_unit a.high b.high hs]
    · change α y = MulAut.conj g (β y)
      rw [conj_central g (β y) (image_central_generator_mem_center β),
        a.image_center, b.image_center, hd]
    · change α z = MulAut.conj g (β z)
      rw [a.image_low, b.image_low, hf, shear_conjugation_coordinates, parity_height,
        mul_zero, zero_add, mul_one, height_toggle a.lowHeight b.lowHeight]
  have hq : QuotientGroup.mk' InnerRange (MulAut.conj g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
  rw [hg, map_mul, hq, one_mul]

/-- The normalized label on the actual outer automorphism group. -/
@[no_expose] noncomputable def sixteenTwoTwoSecondOuterLabel :
    SixteenTwoTwoSecondOuter → SixteenTwoTwoShearOuterLabel :=
  Quotient.lift autLabel (fun α β h => autLabel_eq_of_outer_eq α β (Quotient.sound h))

/-- The label distinguishes all shear outer classes. -/
theorem sixteenTwoTwoSecondOuterLabel_injective :
    Function.Injective sixteenTwoTwoSecondOuterLabel := by
  intro a b hab
  obtain ⟨α, rfl⟩ := QuotientGroup.mk'_surjective InnerRange a
  obtain ⟨β, rfl⟩ := QuotientGroup.mk'_surjective InnerRange b
  exact outer_eq_of_autLabel_eq α β hab

/-- The identity has the zero shear label. -/
theorem sixteenTwoTwoSecondOuterLabel_one :
    sixteenTwoTwoSecondOuterLabel 1 = sixteenTwoTwoShearOuterOne := by
  change autLabel (1 : MulAut H) = sixteenTwoTwoShearOuterOne
  decide +kernel

private theorem projection_aut_element (α : MulAut H) (u : ZMod 32) (v w : ZMod 2) :
    projection (α (elt u v w)) =
      projection (α x) ^ u.val * (projection (α y) ^ v.val * projection (α z) ^ w.val) := by
  rw [reference_word u v w]
  simp only [map_mul, map_pow]

private noncomputable def highProjection (s : Fin 16) (t w : ZMod 2) : ImagePlane :=
  Multiplicative.ofAdd (reduceHeight (odd s), t, w)

private def middleProjection : ImagePlane := Multiplicative.ofAdd (0, 1, 0)

private def lowProjection (f : ZMod 2) : ImagePlane := Multiplicative.ofAdd (0, f, 1)

private theorem reduce_height : ∀ d : ZMod 2, reduceHeight (height d) = 0 := by
  decide +kernel

private theorem projection_image_center (α : MulAut H) (a : SixteenTwoTwoSecondAutCoordinates α) :
    projection (α y) = middleProjection := by
  rw [a.image_center]
  apply Multiplicative.toAdd.injective
  exact Prod.ext (reduce_height a.centerHeight) rfl

private theorem projection_image_low (α : MulAut H) (a : SixteenTwoTwoSecondAutCoordinates α) :
    projection (α z) = lowProjection a.lowMiddle := by
  rw [a.image_low]
  apply Multiplicative.toAdd.injective
  exact Prod.ext (reduce_height a.lowHeight) rfl

set_option maxRecDepth 12000 in
private theorem high_projection_product :
    ∀ (s r : Fin 16) (t w t' w' f : ZMod 2),
      highLabel (highProjection s t w ^ (odd r).val *
        (middleProjection ^ t'.val * lowProjection f ^ w'.val)) =
        (Fin.ofNat 8 ((unitIndex s).val + (unitIndex r).val +
          2 * (unitIndex s).val * (unitIndex r).val), t + t' + f * w', w + w') := by
  intro s
  fin_cases s <;> decide +kernel

private theorem low_projection_product :
    ∀ (s : Fin 16) (t w f e' f' : ZMod 2),
      (highProjection s t w ^ (height e').val *
        (middleProjection ^ f'.val * lowProjection f)).toAdd.2.1 = f + f' := by
  decide +kernel

private theorem center_height_product :
    ∀ (s : Fin 16) (t w a b : ZMod 2),
      ((elt (odd s) t w) ^ (height b).val * elt (height a) 1 0).left.toAdd.1 =
        height (a + b) := by
  decide +kernel

private theorem autLabel_mul (α β : MulAut H) :
    autLabel (α * β) = sixteenTwoTwoShearOuterMul (autLabel α) (autLabel β) := by
  let a := sixteenTwoTwoSecond_aut_coordinates α
  let b := sixteenTwoTwoSecond_aut_coordinates β
  have hxProj : projection (α x) = highProjection a.high a.highMiddle a.highLast :=
    congrArg projection a.image_high
  have hhigh : highLabel (projection (α (β x))) =
      (Fin.ofNat 8 ((unitIndex a.high).val + (unitIndex b.high).val +
        2 * (unitIndex a.high).val * (unitIndex b.high).val),
          a.highMiddle + b.highMiddle + a.lowMiddle * b.highLast, a.highLast + b.highLast) := by
    rw [b.image_high, projection_aut_element, hxProj, projection_image_center α a, projection_image_low α a]
    exact high_projection_product a.high b.high a.highMiddle a.highLast
      b.highMiddle b.highLast a.lowMiddle
  have hcenter : (α (β y)).left.toAdd.1 = height (a.centerHeight + b.centerHeight) := by
    rw [b.image_center, reference_word (height b.centerHeight) 1 0]
    simp only [map_mul, map_pow, show (1 : ZMod 2).val = 1 by decide,
      show (0 : ZMod 2).val = 0 by decide, pow_one, pow_zero, mul_one]
    rw [a.image_high, a.image_center]
    exact center_height_product a.high a.highMiddle a.highLast a.centerHeight b.centerHeight
  have hlow : (projection (α (β z))).toAdd.2.1 = a.lowMiddle + b.lowMiddle := by
    rw [b.image_low, projection_aut_element, hxProj, projection_image_center α a, projection_image_low α a,
      show (1 : ZMod 2).val = 1 by decide, pow_one]
    exact low_projection_product a.high a.highMiddle a.highLast a.lowMiddle b.lowHeight b.lowMiddle
  rw [autLabel_coordinates α a, autLabel_coordinates β b]
  unfold autLabel labelFromImages sixteenTwoTwoShearOuterMul
  simp only [MulAut.mul_apply]
  rw [hhigh, hcenter, height_readback, hlow]

/-- The multiplication of labels agrees with the actual outer product. -/
theorem sixteenTwoTwoSecondOuterLabel_mul (a b : SixteenTwoTwoSecondOuter) :
    sixteenTwoTwoSecondOuterLabel (a * b) =
      sixteenTwoTwoShearOuterMul (sixteenTwoTwoSecondOuterLabel a) (sixteenTwoTwoSecondOuterLabel b) := by
  obtain ⟨α, rfl⟩ := QuotientGroup.mk'_surjective InnerRange a
  obtain ⟨β, rfl⟩ := QuotientGroup.mk'_surjective InnerRange b
  rw [← map_mul]
  exact autLabel_mul α β

end Erdos1160
