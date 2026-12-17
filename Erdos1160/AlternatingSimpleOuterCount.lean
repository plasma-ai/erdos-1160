module

public import Erdos1160.AlternatingSimpleCensus
public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.FixedSocleOuterCount
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Schreier

/-!
# Three generators suffice for the alternating simple groups

Schreier's construction for the full cycle and an adjacent transposition
uses two right coset representatives. One of the four generator values
is the identity.
-/

@[expose] public section

open Equiv
open scoped Pointwise

namespace Erdos1160

/-- Removing the identity from a Schreier generating set of size at most
four gives a generating set of size at most three. -/
theorem rank_alternating_fin_le_three {d : ℕ} (hd : 5 ≤ d) :
    Group.rank (alternatingGroup (Fin d)) ≤ 3 := by
  classical
  let D := Perm (Fin d)
  let H := alternatingGroup (Fin d)
  let c := finRotate d
  let x : Fin d := ⟨0, by omega⟩
  let t := swap x (c x)
  let R : Finset D := {1, t}
  let S : Finset D := {c, t}
  have h2 : 2 ≤ d := by omega
  have hmove : c x ≠ x := Perm.mem_support.mp (by
    rw [show c.support = Finset.univ from support_finRotate_of_le h2]
    exact Finset.mem_univ x)
  have hsign : Perm.sign t = -1 := Perm.sign_swap hmove.symm
  have hparity (g : D) : g * t⁻¹ ∈ H ↔ g ∉ H := by
    change Perm.sign (g * t⁻¹) = 1 ↔ ¬ Perm.sign g = 1
    rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [h, hsign]
  have h1R : (1 : D) ∈ R := by simp [R]
  have htR : t ∈ R := by simp [R]
  have htS : t ∈ S := by simp [S]
  have hR : Subgroup.IsComplement (H : Set D) (R : Set D) := by
    apply Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr
    intro g
    by_cases hg : g ∈ H
    · refine ⟨⟨1, h1R⟩, by simpa using hg, ?_⟩
      rintro ⟨y, hy⟩ h
      have hy' : y = 1 ∨ y = t := by simpa [R] using hy
      rcases hy' with rfl | rfl
      · rfl
      · exact ((hparity g).mp h hg).elim
    · refine ⟨⟨t, htR⟩, (hparity g).mpr hg, ?_⟩
      rintro ⟨y, hy⟩ h
      have hy' : y = 1 ∨ y = t := by simpa [R] using hy
      rcases hy' with rfl | rfl
      · exact (hg (by simpa using h)).elim
      · rfl
  have hS : Subgroup.closure (S : Set D) = ⊤ := by
    simpa only [S, Finset.coe_insert, Finset.coe_singleton] using
      Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le h2) (support_finRotate_of_le h2) x
  let schreier (g : D) : H := ⟨g * (hR.toRightFun g : D)⁻¹, hR.mul_inv_toRightFun_mem g⟩
  let T := (R * S).image schreier
  have hT : Subgroup.closure (T : Set H) = ⊤ :=
    Subgroup.closure_mul_image_eq_top' hR h1R hS
  have hrep : hR.toRightFun t = (⟨t, htR⟩ : (R : Set D)) :=
    (Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hR t).unique
      (hR.mul_inv_toRightFun_mem t) (by change t * t⁻¹ ∈ H; simp)
  have hone : (1 : H) ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨t, ?_, ?_⟩
    · simpa only [one_mul] using Finset.mul_mem_mul h1R htS
    · apply Subtype.ext
      change t * (hR.toRightFun t : D)⁻¹ = 1
      rw [hrep]
      exact mul_inv_cancel t
  have hTcard : T.card ≤ 4 := by
    calc
      _ ≤ (R * S).card := Finset.card_image_le
      _ ≤ R.card * S.card := Finset.card_mul_le
      _ ≤ 2 * 2 := Nat.mul_le_mul (show R.card ≤ 2 from Finset.card_le_two)
        (show S.card ≤ 2 from Finset.card_le_two)
      _ = _ := rfl
  have hgen : Subgroup.closure (↑(T.erase 1) : Set H) = ⊤ := by
    rw [← Subgroup.closure_insert_one, ← Finset.coe_insert, Finset.insert_erase hone, hT]
  have hrank := Group.rank_le hgen
  rw [Finset.card_erase_of_mem hone] at hrank
  change Group.rank H ≤ 3
  omega

/-- Removing the inner automorphisms of a centerless three-generator
group saves one factor of the group order. -/
theorem card_outer_le_sq_of_center_eq_bot_of_rank_le_three {G : Type*} [Group G] [Finite G]
    (hc : Subgroup.center G = ⊥) (hr : Group.rank G ≤ 3) :
    Nat.card (OuterAutomorphismGroup G) ≤ Nat.card G ^ 2 := by
  classical
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  have hconj : Function.Injective (MulAut.conj (G := G)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    rw [← hc]
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hx := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x
    change g * x * g⁻¹ = x at hx
    exact (mul_inv_eq_iff_eq_mul.mp hx).symm
  let I := (MulAut.conj (G := G)).range
  have hI : Nat.card I = Nat.card G := (Nat.card_congr (MonoidHom.ofInjective hconj).toEquiv).symm
  have hcard := I.card_eq_card_quotient_mul_card_subgroup
  rw [hI] at hcard
  apply Nat.le_of_mul_le_mul_right (c := Nat.card G) _ Nat.card_pos
  calc
    _ = Nat.card (MulAut G) := hcard.symm
    _ ≤ Nat.card G ^ Group.rank G := card_mulAut_le_card_pow_rank G
    _ ≤ Nat.card G ^ 3 := Nat.pow_le_pow_right Nat.card_pos hr
    _ = _ := pow_succ _ _

/-- The alternating simple family meets the outer-order hypothesis for
the product-socle profile count. -/
theorem card_outer_le_sq_of_alternating_simple_type {G : FiniteGrp.{0}}
    (h : IsAlternatingSimpleType G) :
    Nat.card (OuterAutomorphismGroup G) ≤ Nat.card G ^ 2 := by
  obtain ⟨d, hd, ⟨e⟩⟩ := h
  apply card_outer_le_sq_of_center_eq_bot_of_rank_le_three
  · apply (Subgroup.eq_bot_iff_card _).mpr
    have hA : Subgroup.center (alternatingGroup (Fin d)) = ⊥ :=
      alternatingGroup.center_eq_bot (by simpa only [Nat.card_fin] using (show 4 ≤ d by omega))
    exact (Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans ((Subgroup.eq_bot_iff_card _).mp hA)
  · exact (Group.rank_congr e).le.trans (rank_alternating_fin_le_three hd)

end Erdos1160

/-- info: 'Erdos1160.card_outer_le_sq_of_alternating_simple_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_outer_le_sq_of_alternating_simple_type
