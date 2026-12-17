module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# An inverted action of order three on a group of order 49

If the fixed subgroup has order seven, the differences between
elements and their images form a subgroup preserved by the
action and its inverter. On this cyclic subgroup the two automorphisms
commute. The action must then be trivial.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.Order29400

theorem inverted_square_action {S : Type} [Group S] [Finite S] [IsMulCommutative S]
    (hs : Nat.card S = 49) (a b : MulAut S)
    (ha : a ^ 3 = 1) (hb : b * a * b⁻¹ = a⁻¹)
    (hf : Nat.card {x : S // a x = x} = 7) : False := by
  classical
  let f : S →* S := {
    toFun x := a x * x⁻¹
    map_one' := by simp
    map_mul' := fun x y => by simp only [map_mul, mul_inv_rev]; ac_rfl }
  have hker : Nat.card f.ker = 7 := by
    have he : (f.ker : Set S) = {x | a x = x} := by
      ext x
      change a x * x⁻¹ = 1 ↔ _
      exact mul_inv_eq_one
    change Nat.card (f.ker : Set S) = 7
    rw [he]
    exact hf
  have hr : Nat.card f.range = 7 := by
    have h := card_ker_mul_card_range f
    rw [hker, hs] at h
    omega
  have hcube (x : S) : a (a (a x)) = x := by
    change (a ^ 3) x = x
    rw [ha]
    rfl
  have hinv (x : S) : a (b (a x)) = b x := by
    have h : a * b * a = b := by
      calc
        _ = a * (b * a * b⁻¹) * b := by group
        _ = b := by rw [hb, mul_inv_cancel, one_mul]
    exact DFunLike.congr_fun h x
  have hm (x : S) : a (f x) = f (a x) := by
    change a (a x * x⁻¹) = _
    rw [map_mul, map_inv]
    rfl
  have hb' (x : S) : b (f x) = f ((b (a x))⁻¹) := by
    change b (a x * x⁻¹) = a ((b (a x))⁻¹) * ((b (a x))⁻¹)⁻¹
    rw [map_mul, map_inv, map_inv, hinv, inv_inv, mul_comm]
  have hcomm (x : S) : a (b (f x)) = b (a (f x)) := by
    by_cases h : f x = 1
    · simp [h]
    have he : zpowers (f x) = f.range := by
      have hd := f.range.orderOf_dvd_natCard (show f x ∈ f.range from ⟨x, rfl⟩)
      rw [hr] at hd
      have ho := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd).resolve_left
        (fun he => h (orderOf_eq_one_iff.mp he))
      exact eq_of_le_of_card_ge (zpowers_le.mpr ⟨x, rfl⟩) (by rw [hr, Nat.card_zpowers, ho])
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (show a (f x) ∈ zpowers (f x) by
      rw [he, hm]; exact ⟨_, rfl⟩)
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (show b (f x) ∈ zpowers (f x) by
      rw [he, hb']; exact ⟨_, rfl⟩)
    rw [← hj, ← hi, map_zpow, map_zpow, ← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm i j]
  have hfix (x : S) : a (f x) = f x := by
    have he : a (a (f x)) = f x := by
      apply b.injective
      have h := hcomm (a x)
      rw [← hm] at h
      exact h.symm.trans (hinv (f x))
    have h := hcube (f x)
    rw [he] at h
    exact h
  have htriv (x : S) : f x = 1 := by
    have h : f x ^ 3 = 1 := by
      calc
        _ = f (a (a x)) * f (a x) * f x := by
          rw [← hm, ← hm, hfix, hfix, pow_succ, pow_two]
        _ = 1 := by
          change a (a (a x)) * (a (a x))⁻¹ * (a (a x) * (a x)⁻¹) * (a x * x⁻¹) = 1
          rw [hcube]
          group
    have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h) (orderOf_dvd_natCard (f x))
    rw [hs] at hd
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  have he : f.ker = ⊤ := eq_top_iff.mpr (fun x _ => htriv x)
  rw [he, card_top, hs] at hker
  contradiction

end Erdos1160.Order29400
