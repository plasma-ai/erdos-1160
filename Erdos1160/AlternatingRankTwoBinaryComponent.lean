module

public import Erdos1160.AlternatingSimpleOuterCount
public import Erdos1160.AlternatingSymmetricBinaryPart
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Linarith

/-!
# Binary bounds for two-generator groups and alternating simple groups
-/

@[expose] public section

open Equiv
open scoped Pointwise

namespace Erdos1160

/-- The two Schreier words associated with the involution both give the identity. -/
theorem rank_alternating_fin_le_two {d : ℕ} (hd : 5 ≤ d) :
    Group.rank (alternatingGroup (Fin d)) ≤ 2 := by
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
  have hrep1 : hR.toRightFun 1 = (⟨1, h1R⟩ : (R : Set D)) :=
    (Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hR 1).unique
      (hR.mul_inv_toRightFun_mem 1) (by simp)
  have hst : schreier t = 1 := by
    apply Subtype.ext
    change t * (hR.toRightFun t : D)⁻¹ = 1
    rw [hrep]
    exact mul_inv_cancel t
  have hs1 : schreier 1 = 1 := by
    apply Subtype.ext
    change 1 * (hR.toRightFun 1 : D)⁻¹ = 1
    simp [hrep1]
  have htt : t * t = 1 := Equiv.swap_mul_self _ _
  let U : Finset H := {schreier c, schreier (t * c)}
  have hTU : (T : Set H) ⊆ Subgroup.closure (U : Set H) := by
    rintro _ hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
    have ha' : a = 1 ∨ a = t := by simpa [R] using ha
    have hb' : b = c ∨ b = t := by simpa [S] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Subgroup.subset_closure (by simp [U])
    · simp [hst]
    · exact Subgroup.subset_closure (by simp [U])
    · simp [htt, hs1]
  have hU : Subgroup.closure (U : Set H) = ⊤ :=
    top_unique (hT ▸ (Subgroup.closure_le _).mpr hTU)
  exact (Group.rank_le (S := U) hU).trans Finset.card_le_two

theorem card_outer_le_of_center_eq_bot_of_rank_le_two {G : Type*} [Group G] [Finite G]
    (hc : Subgroup.center G = ⊥) (hr : Group.rank G ≤ 2) :
    Nat.card (OuterAutomorphismGroup G) ≤ Nat.card G := by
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
    _ ≤ Nat.card G ^ 2 := Nat.pow_le_pow_right Nat.card_pos hr
    _ = _ := pow_two _

/-- A centerless group on two generators meets the simple binary component
bound when twice the square of its binary part is at most its odd part. -/
theorem binary_component_of_rank_two_of_oddPart {G : Type*} [Group G] [Finite G]
    (hc : Subgroup.center G = ⊥) (hr : Group.rank G ≤ 2)
    (h : 2 * (ordProj[2] (Nat.card G)) ^ 2 ≤ oddPart (Nat.card G)) :
    2 * ordProj[2] (Nat.card G) * ordProj[2] (Nat.card (OuterAutomorphismGroup G)) ≤
      oddPart (Nat.card G) ^ 2 := by
  have hO := (Nat.ordProj_le 2 (Nat.card_pos (α := OuterAutomorphismGroup G)).ne').trans
    (card_outer_le_of_center_eq_bot_of_rank_le_two hc hr)
  calc
    _ ≤ 2 * ordProj[2] (Nat.card G) * Nat.card G := Nat.mul_le_mul_left _ hO
    _ = 2 * (ordProj[2] (Nat.card G)) ^ 2 * oddPart (Nat.card G) := by
      conv_lhs => arg 2; rw [← two_pow_mul_oddPart (Nat.card G)]
      rw [pow_two]
      ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (pow_two _).symm

private theorem eight_pow_le_factorial {d : ℕ} (hd : 20 ≤ d) : 8 ^ d ≤ d.factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (d + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Every alternating group of degree at least thirteen satisfies the
binary component bound using only its order and two generators. -/
theorem alternating_binary_component_of_thirteen_le {d : ℕ} (hd : 13 ≤ d) :
    let A := alternatingGroup (Fin d)
    2 * ordProj[2] (Nat.card A) * ordProj[2] (Nat.card (OuterAutomorphismGroup A)) ≤
      oddPart (Nat.card A) ^ 2 := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let a := Nat.card (alternatingGroup (Fin d))
  have hA : 2 * a = d.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using two_mul_nat_card_alternatingGroup (α := Fin d)
  apply binary_component_of_rank_two_of_oddPart
    (alternatingGroup.center_eq_bot (by simpa using (show 4 ≤ d by omega)))
    (rank_alternating_fin_le_two (by omega))
  change 2 * (ordProj[2] a) ^ 2 ≤ oddPart a
  by_cases hl : 20 ≤ d
  · have hp : a ≠ 0 := Nat.card_pos.ne'
    have hv := Nat.factorization_factorial_le_div_pred Nat.prime_two d
    have hval : a.factorization 2 + 1 ≤ d := by
      rw [← hA, Nat.factorization_mul (by decide) hp, Finsupp.add_apply,
        Nat.prime_two.factorization_self] at hv
      simpa [Nat.add_comm] using hv
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) hval
    rw [pow_succ] at htwo
    have hc := Nat.pow_le_pow_left htwo 3
    have he : ((2 : ℕ) ^ d) ^ 3 = 8 ^ d := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    rw [he] at hc
    have hfac := hc.trans (eight_pow_le_factorial hl)
    rw [← hA] at hfac
    apply Nat.le_of_mul_le_mul_left (c := ordProj[2] a) _ (Nat.two_pow_pos _)
    rw [show ordProj[2] a * oddPart a = a from two_pow_mul_oddPart a]
    nlinarith only [hfac]
  · have hsmall : d ≤ 19 := by omega
    have hval : a = d.factorial / 2 := by omega
    rw [hval]
    interval_cases d <;> decide +kernel

/-- A dyadic upper bound on the group order also bounds the binary part
of the outer group when the center is trivial and the rank is at most two. -/
theorem outer_binary_le_of_rank_two_of_lt_two_pow {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hc : Subgroup.center G = ⊥) (hr : Group.rank G ≤ 2) (hsize : Nat.card G < 2 ^ (k + 1)) :
    ordProj[2] (Nat.card (OuterAutomorphismGroup G)) ≤ 2 ^ k := by
  have he := ((Nat.ordProj_le 2 (Nat.card_pos (α := OuterAutomorphismGroup G)).ne').trans
    (card_outer_le_of_center_eq_bot_of_rank_le_two hc hr)).trans_lt hsize
  have hv := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Rounding the outer-order bound down to a power of two covers
degrees eleven and twelve as well. -/
theorem alternating_binary_component_of_eleven_le {d : ℕ} (hd : 11 ≤ d) :
    let A := alternatingGroup (Fin d)
    2 * ordProj[2] (Nat.card A) * ordProj[2] (Nat.card (OuterAutomorphismGroup A)) ≤
      oddPart (Nat.card A) ^ 2 := by
  by_cases h : 13 ≤ d
  · exact alternating_binary_component_of_thirteen_le h
  have hd' : d ≤ 12 := by omega
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let A := alternatingGroup (Fin d)
  have hc : Subgroup.center A = ⊥ :=
    alternatingGroup.center_eq_bot (by simpa using (show 4 ≤ d by omega))
  have hr := rank_alternating_fin_le_two (show 5 ≤ d by omega)
  have hcard : 2 * Nat.card A = d.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using two_mul_nat_card_alternatingGroup (α := Fin d)
  have ha : Nat.card A = d.factorial / 2 := by omega
  let k := if d = 11 then 24 else 27
  have hk : Nat.card A < 2 ^ (k + 1) := by
    rw [ha]
    dsimp [k]
    interval_cases d <;> decide +kernel
  have ho := outer_binary_le_of_rank_two_of_lt_two_pow hc hr hk
  change 2 * ordProj[2] (Nat.card A) * ordProj[2] (Nat.card (OuterAutomorphismGroup A)) ≤ _
  refine (Nat.mul_le_mul_left _ ho).trans ?_
  change 2 * ordProj[2] (Nat.card A) * (2 ^ k) ≤ oddPart (Nat.card A) ^ 2
  rw [ha]
  dsimp [k]
  interval_cases d <;> decide +kernel

/-- At degree seven the two-generator bound already puts the binary outer
order at most 2048. -/
theorem alternating_binary_component_seven :
    let A := alternatingGroup (Fin 7)
    2 * ordProj[2] (Nat.card A) * ordProj[2] (Nat.card (OuterAutomorphismGroup A)) ≤
      oddPart (Nat.card A) ^ 2 := by
  let A := alternatingGroup (Fin 7)
  have hc : Subgroup.center A = ⊥ := alternatingGroup.center_eq_bot (by simp)
  have hr := rank_alternating_fin_le_two (d := 7) (by decide)
  have hfac : 2 * Nat.card A = Nat.factorial 7 := by
    simpa only [Nat.card_perm, Nat.card_fin] using two_mul_nat_card_alternatingGroup (α := Fin 7)
  have hG : Nat.card A = 2520 := by
    rw [show Nat.factorial 7 = 5040 by decide] at hfac
    omega
  have hu := outer_binary_le_of_rank_two_of_lt_two_pow (k := 11) hc hr (by rw [hG]; decide)
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [hG]
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.alternating_binary_component_of_eleven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.alternating_binary_component_of_eleven_le
