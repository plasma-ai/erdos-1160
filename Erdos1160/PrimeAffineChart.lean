module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Extension charts over cyclic semidirect quotients

A prime rotation and a lift of a cyclic complement generator give normal forms.
The induced actions and the full complement power determine the extension group.
-/

@[expose] public section

namespace GroupExtension

variable {N E E' : Type*} [Group N] [Group E] [Group E']
variable {p k : ℕ} {φ : Multiplicative (ZMod k) →* MulAut (Multiplicative (ZMod p))}

/-- Lifts of cyclic generators with an exact rotation relation and the prescribed conjugation. -/
structure PrimeAffineLifts
    (S : GroupExtension N E (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k))) where
  rotation : E
  complement : E
  rightHom_rotation : S.rightHom rotation = SemidirectProduct.inl (Multiplicative.ofAdd 1)
  rightHom_complement : S.rightHom complement = SemidirectProduct.inr (Multiplicative.ofAdd 1)
  rotation_power : rotation ^ p = 1
  conjugation (m n : ℕ) : complement ^ m * rotation ^ n * (complement ^ m)⁻¹ =
    rotation ^ (Multiplicative.toAdd
      (φ (Multiplicative.ofAdd (m : ZMod k)) (Multiplicative.ofAdd (n : ZMod p)))).val

namespace PrimeAffineLifts

variable [NeZero p] [NeZero k]
variable {S : GroupExtension N E (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k))}
variable {S' : GroupExtension N E' (Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k))}

private theorem generator_pow (l i : ℕ) :
    Multiplicative.ofAdd (1 : ZMod l) ^ i = Multiplicative.ofAdd (i : ZMod l) := by
  apply Multiplicative.toAdd.injective
  change i • (1 : ZMod l) = (i : ZMod l)
  rw [nsmul_eq_mul, mul_one]

omit [NeZero k] in
private theorem rotation_pow_add (d : S.PrimeAffineLifts) (i j : ZMod p) :
    d.rotation ^ (i + j).val = d.rotation ^ i.val * d.rotation ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ d.rotation_power).symm

/-- Choose the lift of the prime coordinate before the lift of the complement coordinate. -/
def toSection (d : S.PrimeAffineLifts) : S.Section where
  toFun q := d.rotation ^ (Multiplicative.toAdd q.left).val *
    d.complement ^ (Multiplicative.toAdd q.right).val
  rightInverse_rightHom := by
    intro q
    rw [map_mul, map_pow, map_pow, d.rightHom_rotation, d.rightHom_complement,
      ← map_pow (SemidirectProduct.inl (φ := φ)),
      ← map_pow (SemidirectProduct.inr (φ := φ)), generator_pow, generator_pow,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact SemidirectProduct.inl_left_mul_inr_right q

@[simp]
theorem section_apply (d : S.PrimeAffineLifts)
    (q : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k)) :
    d.toSection q = d.rotation ^ (Multiplicative.toAdd q.left).val *
      d.complement ^ (Multiplicative.toAdd q.right).val := rfl

@[simp]
theorem section_one (d : S.PrimeAffineLifts) : d.toSection 1 = 1 := by
  simp only [section_apply, SemidirectProduct.one_left, SemidirectProduct.one_right,
    toAdd_one, ZMod.val_zero, pow_zero, mul_one]

/-- The full complement power as an element of the extension kernel. -/
noncomputable def complementPower (d : S.PrimeAffineLifts) : N :=
  Function.invFun S.inl (d.complement ^ k)

omit [NeZero p] [NeZero k] in
private theorem inl_complementPower (d : S.PrimeAffineLifts) :
    S.inl d.complementPower = d.complement ^ k := by
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    map_pow, d.rightHom_complement, ← map_pow, generator_pow, ZMod.natCast_self]
  exact map_one _

omit [NeZero p] [NeZero k] in
private theorem complementPower_commute (d : S.PrimeAffineLifts) (n : ℕ) :
    Commute (d.complement ^ k) (d.rotation ^ n) := by
  have h := d.conjugation k n
  rw [ZMod.natCast_self] at h
  change d.complement ^ k * d.rotation ^ n * (d.complement ^ k)⁻¹ =
    d.rotation ^ (Multiplicative.toAdd (φ 1 (Multiplicative.ofAdd (n : ZMod p)))).val at h
  rw [map_one, MulAut.one_apply, toAdd_ofAdd, ZMod.val_natCast,
    ← pow_eq_pow_mod _ d.rotation_power] at h
  exact mul_inv_eq_iff_eq_mul.mp h

private noncomputable def factor (d : S.PrimeAffineLifts)
    (q t : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k)) : N :=
  d.complementPower ^ (((Multiplicative.toAdd q.right).val +
    (Multiplicative.toAdd t.right).val) / k)

private theorem mul_section (d : S.PrimeAffineLifts)
    (q t : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k)) :
    d.toSection q * d.toSection t = S.inl (d.factor q t) * d.toSection (q * t) := by
  let i := (Multiplicative.toAdd q.left).val
  let j := (Multiplicative.toAdd q.right).val
  let m := (Multiplicative.toAdd t.left).val
  let n := (Multiplicative.toAdd t.right).val
  let v := Multiplicative.toAdd (φ q.right t.left)
  have hconj := d.conjugation j m
  dsimp only [j, m] at hconj
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hconj
  have hcross : d.complement ^ j * d.rotation ^ m = d.rotation ^ v.val * d.complement ^ j :=
    mul_inv_eq_iff_eq_mul.mp hconj
  have hrot : d.rotation ^ i * d.rotation ^ v.val =
      d.rotation ^ (Multiplicative.toAdd (q * t).left).val :=
    (d.rotation_pow_add (Multiplicative.toAdd q.left) v).symm
  have hcomp : (Multiplicative.toAdd (q * t).right).val = (j + n) % k :=
    ZMod.val_add _ _
  have hpow : d.complement ^ (j + n) =
      (d.complement ^ k) ^ ((j + n) / k) * d.complement ^ ((j + n) % k) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  change (d.rotation ^ i * d.complement ^ j) * (d.rotation ^ m * d.complement ^ n) = _
  calc
    _ = (d.rotation ^ i * d.rotation ^ v.val) * (d.complement ^ j * d.complement ^ n) := by
      rw [mul_assoc, ← mul_assoc (d.complement ^ j), hcross]
      simp only [mul_assoc]
    _ = d.rotation ^ (Multiplicative.toAdd (q * t).left).val * d.complement ^ (j + n) := by
      rw [hrot, pow_add]
    _ = (d.complement ^ k) ^ ((j + n) / k) * d.toSection (q * t) := by
      rw [hpow, ← mul_assoc,
        ((d.complementPower_commute (Multiplicative.toAdd (q * t).left).val).pow_left _).eq.symm,
        mul_assoc, section_apply, hcomp]
    _ = _ := by rw [factor, map_pow, inl_complementPower]

private theorem factorSet_eq_factor (d : S.PrimeAffineLifts)
    (q t : Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k)) :
    d.toSection.factorSet q t = d.factor q t := by
  change Function.invFun S.inl (d.toSection q * d.toSection t * (d.toSection (q * t))⁻¹) = _
  rw [d.mul_section, mul_inv_cancel_right, Function.leftInverse_invFun S.inl_injective]

/-- The actions of the chosen lifts and the complement power determine the extension group. -/
theorem mulEquiv_of_same_data (d : S.PrimeAffineLifts) (d' : S'.PrimeAffineLifts)
    (hr : S.conjAct d.rotation = S'.conjAct d'.rotation)
    (hs : S.conjAct d.complement = S'.conjAct d'.complement)
    (hc : d.complementPower = d'.complementPower) : Nonempty (E ≃* E') := by
  apply Section.mulEquiv_of_same_data d.toSection d'.toSection d.section_one d'.section_one
  · intro q _
    simp only [section_apply, map_mul, map_pow, hr, hs]
  · intro q t _ _
    rw [d.factorSet_eq_factor, d'.factorSet_eq_factor]
    simp only [factor, hc]

end PrimeAffineLifts

end GroupExtension
