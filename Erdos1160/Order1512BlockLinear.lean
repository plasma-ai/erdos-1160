module

public import Erdos1160.Order1512SevenCoordinates
public import Mathlib.Algebra.Group.Units.Equiv

import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Option

/-!
# Coordinates for the order-1512 Sylow seven normalizer
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The coordinate permutations with zero translation part. -/
def order1512BlockLinearHom : Perm (Fin 5) × (ZMod 7)ˣ →* Perm Order1512Points where
  toFun v := (v.1.prodCongr v.2.mulLeft).optionCongr
  map_one' := by
    apply Equiv.ext
    rintro (_ | ⟨i, x⟩)
    · rfl
    · change some (i, (1 : ZMod 7) * x) = some (i, x)
      rw [one_mul]
  map_mul' v w := by
    apply Equiv.ext
    rintro (_ | ⟨i, x⟩)
    · rfl
    · change some (v.1 (w.1 i), ((v.2 * w.2 : (ZMod 7)ˣ) : ZMod 7) * x) =
        some (v.1 (w.1 i), (v.2 : ZMod 7) * ((w.2 : ZMod 7) * x))
      rw [Units.val_mul, mul_assoc]

@[simp] theorem order1512BlockLinearHom_none (v : Perm (Fin 5) × (ZMod 7)ˣ) :
    order1512BlockLinearHom v none = none := rfl

@[simp] theorem order1512BlockLinearHom_some (v : Perm (Fin 5) × (ZMod 7)ˣ)
    (i : Fin 5) (x : ZMod 7) :
    order1512BlockLinearHom v (some (i, x)) = some (v.1 i, (v.2 : ZMod 7) * x) := rfl

theorem order1512BlockLinearHom_injective : Function.Injective order1512BlockLinearHom := by
  intro v w h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun u : Perm Order1512Points => u (some (i, 0))) h
    rw [order1512BlockLinearHom_some, order1512BlockLinearHom_some] at hi
    exact congrArg Prod.fst (Option.some.inj hi)
  · apply Units.ext
    have hu := congrArg (fun u : Perm Order1512Points => u (some (0, 1))) h
    rw [order1512BlockLinearHom_some, order1512BlockLinearHom_some] at hu
    simpa only [mul_one] using congrArg Prod.snd (Option.some.inj hu)

/-- A linear block permutation centralizes the marked translation exactly
when its multiplier is trivial. -/
theorem order1512BlockLinear_mem_centralizer_iff (v : Perm (Fin 5) × (ZMod 7)ˣ) :
    order1512BlockLinearHom v ∈ centralizer (zpowers order1512SevenShift : Set (Perm Order1512Points)) ↔
      v.2 = 1 := by
  constructor
  · intro h
    have hc := Subgroup.mem_centralizer_iff.mp h order1512SevenShift (mem_zpowers _)
    have hz := congrArg (fun z : Perm Order1512Points => z (some (0, 0))) hc
    simp only [Perm.mul_apply, order1512BlockLinearHom_some, order1512SevenShift_some,
      mul_zero, zero_add, mul_one] at hz
    apply Units.ext
    exact (congrArg Prod.snd (Option.some.inj hz)).symm
  · intro h
    have hc : Commute (order1512BlockLinearHom v) order1512SevenShift := by
      change order1512BlockLinearHom v * order1512SevenShift =
        order1512SevenShift * order1512BlockLinearHom v
      apply Equiv.ext
      rintro (_ | ⟨i, x⟩) <;> simp [Perm.mul_apply, h]
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨n, rfl⟩
    exact (hc.zpow_right n).eq.symm

/-- Changing the origin separately in each moving block. -/
def order1512BlockTranslation (b : Fin 5 → ZMod 7) : Perm Order1512Points where
  toFun := Option.map fun p => (p.1, p.2 + b p.1)
  invFun := Option.map fun p => (p.1, p.2 - b p.1)
  left_inv := by rintro (_ | ⟨i, x⟩) <;> simp
  right_inv := by rintro (_ | ⟨i, x⟩) <;> simp

@[simp] theorem order1512BlockTranslation_none (b : Fin 5 → ZMod 7) :
    order1512BlockTranslation b none = none := rfl

@[simp] theorem order1512BlockTranslation_some (b : Fin 5 → ZMod 7) (i : Fin 5) (x : ZMod 7) :
    order1512BlockTranslation b (some (i, x)) = some (i, x + b i) := rfl

@[simp] theorem order1512BlockTranslation_symm_none (b : Fin 5 → ZMod 7) :
    (order1512BlockTranslation b).symm none = none := rfl

@[simp] theorem order1512BlockTranslation_symm_some
    (b : Fin 5 → ZMod 7) (i : Fin 5) (x : ZMod 7) :
    (order1512BlockTranslation b).symm (some (i, x)) = some (i, x - b i) := rfl

theorem order1512BlockTranslation_commute_shift (b : Fin 5 → ZMod 7) :
    Commute (order1512BlockTranslation b) order1512SevenShift := by
  change order1512BlockTranslation b * order1512SevenShift =
    order1512SevenShift * order1512BlockTranslation b
  apply Equiv.ext
  rintro (_ | ⟨i, x⟩)
  · simp only [Perm.mul_apply, order1512BlockTranslation_none, order1512SevenShift_none]
  · simp only [Perm.mul_apply, order1512BlockTranslation_some, order1512SevenShift_some]
    rw [add_right_comm]

private theorem order1512_shift_pow_some (n : ℕ) (i : Fin 5) (x : ZMod 7) :
    (order1512SevenShift ^ n) (some (i, x)) = some (i, x + (n : ZMod 7)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, order1512SevenShift_some, Nat.cast_succ, add_assoc]

/-- A normalizer element permutes the moving blocks and acts with one
common nonzero multiplier and a separate translation in each block. -/
theorem exists_order1512_block_coordinates (g : Perm Order1512Points)
    (hg : g ∈ normalizer (zpowers order1512SevenShift : Set (Perm Order1512Points))) :
    ∃ s : Perm (Fin 5), ∃ u : (ZMod 7)ˣ, ∃ b : Fin 5 → ZMod 7, g none = none ∧
      ∀ (i : Fin 5) (x : ZMod 7), g (some (i, x)) = some (s i, (u : ZMod 7) * x + b i) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let c := order1512SevenShift
  have hconj : MulAut.conj g c ∈ zpowers c := by
    rw [← Subgroup.mem_normalizer_iff_map_conj_eq.mp hg]
    exact Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom (mem_zpowers c)
  obtain ⟨k, hk, hkg⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hconj)
  have hk7 : k < 7 := by
    simpa only [Finset.mem_range, order1512SevenShift_order, c] using hk
  have hk0 : k ≠ 0 := by
    intro h0
    have hc : c = 1 := (MulAut.conj g).injective (by simpa [h0] using hkg.symm)
    have ho : orderOf c = 1 := by rw [hc, orderOf_one]
    exact (by decide : (7 : ℕ) ≠ 1) (order1512SevenShift_order.symm.trans ho)
  have hkZ : (k : ZMod 7) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hk7, ZMod.val_zero] at hv
    exact hk0 hv
  let u := Units.mk0 (k : ZMod 7) hkZ
  have hgc : g * c = c ^ k * g := by
    have h := congrArg (fun z : Perm Order1512Points => z * g) hkg
    change c ^ k * g = (g * c * g⁻¹) * g at h
    rw [mul_assoc (g * c), inv_mul_cancel, mul_one] at h
    exact h.symm
  have hstep (x : Order1512Points) : g (order1512SevenShift x) = (order1512SevenShift ^ k) (g x) :=
    congrArg (fun z : Perm Order1512Points => z x) hgc
  have hfix (x : Order1512Points) (hx : (order1512SevenShift ^ k) x = x) : x = none := by
    cases x with
    | none => rfl
    | some z =>
      rw [order1512_shift_pow_some] at hx
      have he := congrArg Prod.snd (Option.some.inj hx)
      have he' : z.2 + (k : ZMod 7) = z.2 + 0 := by simpa only [add_zero] using he
      exact (hkZ (add_left_cancel he')).elim
  have hnone : g none = none := hfix (g none) (by
    simpa only [order1512SevenShift_none] using (hstep none).symm)
  have horigin (i : Fin 5) : ∃ z : Fin 5 × ZMod 7, g (some (i, 0)) = some z := by
    cases h : g (some (i, 0)) with
    | none =>
      have H := g.injective (h.trans hnone.symm)
      cases H
    | some z => exact ⟨z, rfl⟩
  choose y hy using horigin
  have hnat (i : Fin 5) (n : ℕ) :
      g (some (i, (n : ZMod 7))) = some ((y i).1, (k : ZMod 7) * (n : ZMod 7) + (y i).2) := by
    induction n with
    | zero => simpa using hy i
    | succ n ih =>
      have h := hstep (some (i, (n : ZMod 7)))
      rw [order1512SevenShift_some, ih, order1512_shift_pow_some] at h
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc, add_left_comm, add_comm] using h
  have hcoord (i : Fin 5) (x : ZMod 7) :
      g (some (i, x)) = some ((y i).1, (u : ZMod 7) * x + (y i).2) := by
    change g (some (i, x)) = some ((y i).1, (k : ZMod 7) * x + (y i).2)
    simpa only [ZMod.natCast_zmod_val] using hnat i x.val
  have hsi : Function.Injective (fun i : Fin 5 => (y i).1) := by
    intro i j hij
    change (y i).1 = (y j).1 at hij
    let x := (↑u⁻¹ : ZMod 7) * ((y i).2 - (y j).2)
    have hx := hcoord j x
    have hval : (u : ZMod 7) * x + (y j).2 = (y i).2 := by
      change (u : ZMod 7) * (↑u⁻¹ * ((y i).2 - (y j).2)) + (y j).2 = (y i).2
      rw [u.mul_inv_cancel_left, sub_add_cancel]
    rw [hval, ← hij] at hx
    exact congrArg Prod.fst (Option.some.inj (g.injective ((hy i).trans hx.symm)))
  let s : Perm (Fin 5) := Equiv.ofBijective _ ⟨hsi, Finite.surjective_of_injective hsi⟩
  exact ⟨s, u, fun i => (y i).2, hnone, hcoord⟩

end Erdos1160
