module

public import Erdos1160.SixteenTwoTwoThirdReferenceOuterBudget
public import Erdos1160.SixteenTwoTwoTransvectionOuterCoordinates

import all Erdos1160.SixteenTwoTwoMarkedReferences
import Erdos1160.HigmanGroup
import Mathlib.Tactic.Ring

/-!
# Automorphism coordinates for the transvection reference

An automorphism is read from its images of the cyclic-thirty-two generator
and of the complement generator. The central commutator is fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The reference with a transvection on the marked subgroup. -/
abbrev SixteenTwoTwoThirdReference := SixteenTwoTwoReferenceGroup 2

/-- Coordinates in the explicit semidirect product. -/
def sixteenTwoTwoThirdElement (u : ZMod 32) (v w : ZMod 2) : SixteenTwoTwoThirdReference :=
  ⟨Multiplicative.ofAdd (u, v), Multiplicative.ofAdd w⟩

local notation "H" => SixteenTwoTwoThirdReference
local notation "elt" => sixteenTwoTwoThirdElement
local notation "x" => elt 1 0 0
local notation "y" => elt 0 1 0
local notation "z" => elt 0 0 1

/-- Odd coordinates in the cyclic-thirty-two factor, indexed by their halves. -/
noncomputable def sixteenTwoTwoOddCoordinate (s : Fin 16) : ZMod 32 :=
  ((2 * s.val + 1 : ℕ) : ZMod 32)

/-- The possible first coordinates of an involution in the reference group. -/
noncomputable def sixteenTwoTwoInvolutionCoordinate (e : ZMod 2) : ZMod 32 :=
  ((16 * e.val : ℕ) : ZMod 32)

private theorem reference_word : ∀ (u : ZMod 32) (v w : ZMod 2),
    elt u v w = x ^ u.val * (y ^ v.val * z ^ w.val) := by
  decide +kernel

private theorem reference_commutator : z * x * (x * z)⁻¹ = y := by
  decide +kernel

private theorem reference_generators_do_not_commute : x * z ≠ z * x := by
  decide +kernel

/-- The two noncentral generator images determine an automorphism. -/
theorem sixteenTwoTwoThird_aut_ext (α β : MulAut H) (hx : α x = β x) (hz : α z = β z) :
    α = β := by
  have hy : α y = β y := by
    rw [← reference_commutator]
    simp only [map_mul, map_inv, hx, hz]
  apply MulEquiv.ext
  intro g
  have hg : g = x ^ g.left.toAdd.1.val * (y ^ g.left.toAdd.2.val * z ^ g.right.toAdd.val) :=
    reference_word g.left.toAdd.1 g.left.toAdd.2 g.right.toAdd
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  simp only [map_mul, map_pow, hx, hy, hz]

private theorem oddCoordinate_of_pow_sixteen_ne_one :
    ∀ (u : ZMod 32) (v w : ZMod 2), elt u v w ^ 16 ≠ 1 →
      sixteenTwoTwoOddCoordinate (Fin.ofNat 16 (u.val / 2)) = u := by
  decide +kernel

private theorem square_one_coordinate :
    ∀ (u : ZMod 32) (v w : ZMod 2), elt u v w ^ 2 = 1 →
      parity u = 0 ∧ sixteenTwoTwoInvolutionCoordinate (↑(u.val / 16) : ZMod 2) = u := by
  decide +kernel

private theorem reference_commutator_from_coordinates :
    ∀ (s : Fin 16) (v w e f : ZMod 2),
      let a := elt (sixteenTwoTwoOddCoordinate s) v w
      let b := elt (sixteenTwoTwoInvolutionCoordinate e) f 1
      b * a * (a * b)⁻¹ = y := by
  decide +kernel

/-- The automorphism data retain exactly the two generator images. -/
structure SixteenTwoTwoThirdAutCoordinates (α : MulAut SixteenTwoTwoThirdReference) where
  high : Fin 16
  highMiddle : ZMod 2
  highLast : ZMod 2
  low : ZMod 2
  lowMiddle : ZMod 2
  image_high : α x = elt (sixteenTwoTwoOddCoordinate high) highMiddle highLast
  image_low : α z = elt (sixteenTwoTwoInvolutionCoordinate low) lowMiddle 1
  fixes_commutator : α y = y

/-- The actual automorphisms have the prescribed odd and involution coordinates. -/
@[no_expose] noncomputable def sixteenTwoTwoThird_aut_coordinates (α : MulAut H) :
    SixteenTwoTwoThirdAutCoordinates α := by
  let a := α x
  let b := α z
  have hpow : a ^ 16 ≠ 1 := by
    intro h
    have h₀ : x ^ 16 ≠ 1 := by decide +kernel
    apply h₀
    apply α.injective
    rw [map_pow, map_one]
    exact h
  let s := Fin.ofNat 16 (a.left.toAdd.1.val / 2)
  have hs : sixteenTwoTwoOddCoordinate s = a.left.toAdd.1 :=
    oddCoordinate_of_pow_sixteen_ne_one a.left.toAdd.1 a.left.toAdd.2 a.right.toAdd hpow
  have hsq : b ^ 2 = 1 := by
    change α z ^ 2 = 1
    rw [← map_pow, show z ^ 2 = 1 by decide +kernel, map_one]
  obtain ⟨heven, he⟩ :=
    square_one_coordinate b.left.toAdd.1 b.left.toAdd.2 b.right.toAdd hsq
  have hbne : b ∉ Subgroup.center H := by
    intro hb
    apply reference_generators_do_not_commute
    apply α.injective
    simpa only [map_mul] using Subgroup.mem_center_iff.mp hb (α x)
  have hbLast : b.right.toAdd = 1 := by
    rcases Higman.zmod_two_cases b.right.toAdd with h | h
    · exfalso
      apply hbne
      have hbq : rightHom 2 b = 1 := by
        apply Multiplicative.toAdd.injective
        funext j
        exact heven
      rw [← inlData_fromEven_of_rightHom_eq_one 2 b hbq]
      exact (inl_mem_center_iff 2 (fromEven 2 b)).mpr (Or.inr h)
    · exact h
  let e : ZMod 2 := ↑(b.left.toAdd.1.val / 16)
  have ha : α x = elt (sixteenTwoTwoOddCoordinate s) a.left.toAdd.2 a.right.toAdd := by
    change elt a.left.toAdd.1 a.left.toAdd.2 a.right.toAdd = _
    exact congrArg (fun u => elt u a.left.toAdd.2 a.right.toAdd) hs.symm
  have hb : α z = elt (sixteenTwoTwoInvolutionCoordinate e) b.left.toAdd.2 1 := by
    change elt b.left.toAdd.1 b.left.toAdd.2 b.right.toAdd = _
    exact congrArg₂ (fun u w => elt u b.left.toAdd.2 w) he.symm hbLast
  refine ⟨s, a.left.toAdd.2, a.right.toAdd, e, b.left.toAdd.2, ha, hb, ?_⟩
  conv_lhs => rw [← reference_commutator]
  simp only [map_mul, map_inv, ha, hb]
  exact reference_commutator_from_coordinates s a.left.toAdd.2 a.right.toAdd e b.left.toAdd.2

private abbrev ImagePlane := Multiplicative (ZMod 32 × ZMod 2)

private theorem complement_first_eq : ∀ (q : Multiplicative (ZMod 2)) (u : ZMod 32) (v : ZMod 2),
    (sixteenTwoTwoReferenceComplementAction 2 q (Multiplicative.ofAdd (u, v))).toAdd.1 = u := by
  decide +kernel

private def projection : H →* ImagePlane where
  toFun a := Multiplicative.ofAdd (a.left.toAdd.1, a.right.toAdd)
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (congrArg (a.left.toAdd.1 + ·)
      (complement_first_eq a.right b.left.toAdd.1 b.left.toAdd.2)) rfl

private theorem projection_conj (a b : H) : projection (MulAut.conj a b) = projection b := by
  simp only [MulAut.conj_apply, map_mul, map_inv]
  rw [mul_comm (projection a) (projection b), mul_inv_cancel_right]

private def labelFromImages (a b : ImagePlane) : SixteenTwoTwoOuterLabel :=
  (Fin.ofNat 16 (a.toAdd.1.val / 2), a.toAdd.2, ↑(b.toAdd.1.val / 16))

private def autLabel (α : MulAut H) : SixteenTwoTwoOuterLabel :=
  labelFromImages (projection (α x)) (projection (α z))

private theorem oddCoordinate_readback : ∀ s : Fin 16,
    Fin.ofNat 16 ((sixteenTwoTwoOddCoordinate s).val / 2) = s := by
  decide +kernel

private theorem involutionCoordinate_readback : ∀ e : ZMod 2,
    (↑((sixteenTwoTwoInvolutionCoordinate e).val / 16) : ZMod 2) = e := by
  decide +kernel

private theorem autLabel_coordinates (α : MulAut H) (a : SixteenTwoTwoThirdAutCoordinates α) :
    autLabel α = (a.high, a.highLast, a.low) := by
  unfold autLabel
  rw [a.image_high, a.image_low]
  exact Prod.ext (oddCoordinate_readback a.high)
    (Prod.ext rfl (involutionCoordinate_readback a.low))

private theorem third_conjugation_coordinates :
    ∀ (p q : ZMod 2) (u : ZMod 32) (v w : ZMod 2),
      MulAut.conj (elt (p.val : ZMod 32) 0 q) (elt u v w) =
        elt u (v + q * parity u + p * w) w := by
  decide +kernel

private theorem parity_oddCoordinate : ∀ s : Fin 16,
    parity (sixteenTwoTwoOddCoordinate s) = 1 := by
  decide +kernel

private theorem parity_involutionCoordinate : ∀ e : ZMod 2,
    parity (sixteenTwoTwoInvolutionCoordinate e) = 0 := by
  decide +kernel

private abbrev InnerRange := (MulAut.conj : H →* MulAut H).range

/-- The outer automorphism group of the transvection reference. -/
abbrev SixteenTwoTwoThirdOuter :=
  MulAut H ⧸ (MulAut.conj : H →* MulAut H).range

private theorem autLabel_eq_of_outer_eq (α β : MulAut H)
    (h : QuotientGroup.mk' InnerRange α = QuotientGroup.mk' InnerRange β) :
    autLabel α = autLabel β := by
  have hker : α * β⁻¹ ∈ InnerRange := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hker
  have hα : α = MulAut.conj a * β := by rw [ha, inv_mul_cancel_right]
  rw [hα]
  simp only [autLabel, MulAut.mul_apply, projection_conj]

private theorem outer_eq_of_autLabel_eq (α β : MulAut H) (h : autLabel α = autLabel β) :
    QuotientGroup.mk' InnerRange α = QuotientGroup.mk' InnerRange β := by
  let a := sixteenTwoTwoThird_aut_coordinates α
  let b := sixteenTwoTwoThird_aut_coordinates β
  rw [autLabel_coordinates α a, autLabel_coordinates β b] at h
  have hs : a.high = b.high := congrArg Prod.fst h
  have hw : a.highLast = b.highLast := congrArg (fun p : SixteenTwoTwoOuterLabel => p.2.1) h
  have he : a.low = b.low := congrArg (fun p : SixteenTwoTwoOuterLabel => p.2.2) h
  let p := a.lowMiddle - b.lowMiddle
  let q := a.highMiddle - b.highMiddle - p * b.highLast
  let g := elt (p.val : ZMod 32) 0 q
  have hg : α = MulAut.conj g * β := by
    apply sixteenTwoTwoThird_aut_ext
    · change α x = MulAut.conj g (β x)
      rw [a.image_high, b.image_high, hs, hw, third_conjugation_coordinates, parity_oddCoordinate]
      have ht : b.highMiddle + q * 1 + p * b.highLast = a.highMiddle := by
        dsimp [q]
        ring
      rw [ht]
    · change α z = MulAut.conj g (β z)
      rw [a.image_low, b.image_low, he, third_conjugation_coordinates, parity_involutionCoordinate]
      have ht : b.lowMiddle + q * 0 + p * 1 = a.lowMiddle := by
        dsimp [p]
        ring
      rw [ht]
  have hq : QuotientGroup.mk' InnerRange (MulAut.conj g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
  rw [hg, map_mul, hq, one_mul]

/-- The outer label records the three generator coordinates invariant
under inner conjugation. -/
@[no_expose] def sixteenTwoTwoThirdOuterLabel :
    SixteenTwoTwoThirdOuter → SixteenTwoTwoOuterLabel :=
  Quotient.lift autLabel (fun α β h => autLabel_eq_of_outer_eq α β (Quotient.sound h))

/-- The three outer coordinates distinguish the outer classes. -/
theorem sixteenTwoTwoThirdOuterLabel_injective :
    Function.Injective sixteenTwoTwoThirdOuterLabel := by
  intro a b hab
  obtain ⟨α, rfl⟩ := QuotientGroup.mk'_surjective InnerRange a
  obtain ⟨β, rfl⟩ := QuotientGroup.mk'_surjective InnerRange b
  exact outer_eq_of_autLabel_eq α β hab

/-- The identity picks the zero outer label. -/
theorem sixteenTwoTwoThirdOuterLabel_one :
    sixteenTwoTwoThirdOuterLabel 1 = sixteenTwoTwoOuterOne := by
  change autLabel (1 : MulAut H) = sixteenTwoTwoOuterOne
  decide +kernel

private theorem projection_aut_element (α : MulAut H) (a : SixteenTwoTwoThirdAutCoordinates α)
    (u : ZMod 32) (v w : ZMod 2) :
    projection (α (elt u v w)) = projection (α x) ^ u.val * projection (α z) ^ w.val := by
  rw [reference_word u v w]
  simp only [map_mul, map_pow, a.fixes_commutator, show projection y = 1 by rfl, one_pow, one_mul]

private noncomputable def highProjection (s : Fin 16) (w : ZMod 2) : ImagePlane :=
  Multiplicative.ofAdd (sixteenTwoTwoOddCoordinate s, w)

private noncomputable def lowProjection (e : ZMod 2) : ImagePlane :=
  Multiplicative.ofAdd (sixteenTwoTwoInvolutionCoordinate e, 1)

set_option maxRecDepth 12000 in
private theorem label_product_coordinates :
    ∀ (s t : Fin 16) (w v e f : ZMod 2),
      labelFromImages
        (highProjection s w ^ (sixteenTwoTwoOddCoordinate t).val *
          lowProjection e ^ v.val)
        (highProjection s w ^ (sixteenTwoTwoInvolutionCoordinate f).val *
          lowProjection e) =
        sixteenTwoTwoOuterMul (s, w, e) (t, v, f) := by
  decide +kernel

private theorem autLabel_mul (α β : MulAut H) :
    autLabel (α * β) = sixteenTwoTwoOuterMul (autLabel α) (autLabel β) := by
  let a := sixteenTwoTwoThird_aut_coordinates α
  let b := sixteenTwoTwoThird_aut_coordinates β
  rw [autLabel_coordinates α a, autLabel_coordinates β b]
  unfold autLabel
  simp only [MulAut.mul_apply]
  rw [b.image_high, b.image_low,
    projection_aut_element α a (sixteenTwoTwoOddCoordinate b.high) b.highMiddle b.highLast,
    projection_aut_element α a (sixteenTwoTwoInvolutionCoordinate b.low) b.lowMiddle 1]
  rw [a.image_high, a.image_low]
  rw [show (1 : ZMod 2).val = 1 by decide, pow_one]
  exact label_product_coordinates a.high b.high a.highLast b.highLast a.low b.low

/-- The coordinate product is the product of actual outer automorphisms. -/
theorem sixteenTwoTwoThirdOuterLabel_mul (a b : SixteenTwoTwoThirdOuter) :
    sixteenTwoTwoThirdOuterLabel (a * b) =
      sixteenTwoTwoOuterMul (sixteenTwoTwoThirdOuterLabel a) (sixteenTwoTwoThirdOuterLabel b) := by
  obtain ⟨α, rfl⟩ := QuotientGroup.mk'_surjective InnerRange a
  obtain ⟨β, rfl⟩ := QuotientGroup.mk'_surjective InnerRange b
  rw [← map_mul]
  exact autLabel_mul α β

end Erdos1160
