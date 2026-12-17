module

public import Erdos1160.Order2520InvariantOrbitCount
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The two orbit sizes for the order-21 action
-/

@[expose] public section

open Finset Subgroup MulAction

namespace Erdos1160

/-- In a group of order nine, any involutive automorphism preserves a subgroup of order three. -/
theorem involutive_preserves_three_line {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 9) (a : MulAut P) (ha : Function.Involutive a) :
    ∃ L : Subgroup P, Nat.card L = 3 ∧ L.map a.toMonoidHom = L := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases hfix : MonoidHom.FixedPointFree a
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP]; decide)
    refine ⟨zpowers x, (Nat.card_zpowers x).trans hx, ?_⟩
    rw [MonoidHom.map_zpowers]
    have he : a x = x⁻¹ := congrFun (hfix.coe_eq_inv_of_involutive ha) x
    change zpowers (a x) = zpowers x
    rw [he, zpowers_inv]
  · change ¬ ∀ x : P, a x = x → x = 1 at hfix
    push Not at hfix
    obtain ⟨x, hx, hx1⟩ := hfix
    have hd := orderOf_dvd_natCard x
    rw [hP] at hd
    have hcases : ∀ i ∈ (9 : ℕ).divisors, i ≠ 1 → i = 3 ∨ i = 9 := by decide +kernel
    obtain h | h := hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (fun he => hx1 (orderOf_eq_one_iff.mp he))
    · refine ⟨zpowers x, (Nat.card_zpowers x).trans h, ?_⟩
      rw [MonoidHom.map_zpowers]
      change zpowers (a x) = zpowers x
      rw [hx]
    · refine ⟨zpowers (x ^ 3), ?_, ?_⟩
      · rw [Nat.card_zpowers, orderOf_pow, h]
        decide
      · rw [MonoidHom.map_zpowers, map_pow]
        change zpowers ((a x) ^ 3) = zpowers (x ^ 3)
        rw [hx]

/-- An action of a three-group on each seven-element orbit has a fixed representative.
Together with the 595 possible edges on 35 vertices, ten fixed pairs suffice for the entire census. -/
theorem card_invariant_sets_of_order21_edges {N E : Type*} [Group N] [Finite E] [MulAction N E]
    (C : Subgroup N) (hC : IsPGroup 3 C) (hE : Nat.card E ≤ 595)
    (hfix : Nat.card (fixedPoints C E) ≤ 10)
    (hshape : ∀ o : orbitRel.Quotient N E, Nat.card o.orbit = 7 ∨ Nat.card o.orbit = 21) :
    Nat.card {S : Set E // S.ncard ≤ 70 ∧ ∀ (g : N) (x : E), x ∈ S → g • x ∈ S} ≤
      2 ^ 10 * 29 ^ 3 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let Ω := orbitRel.Quotient N E
  let short := {o : Ω // Nat.card o.orbit = 7}
  let long := {o : Ω // Nat.card o.orbit = 21}
  have witness (o : short) : ∃ x : fixedPoints C E, x.val ∈ o.val.orbit := by
    have hm := hC.card_modEq_card_fixedPoints o.val.orbit
    rw [o.property] at hm
    have hp : Nonempty (fixedPoints C o.val.orbit) := by
      apply Finite.card_pos_iff.mp
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hm
      exact (by decide : ¬ 7 ≡ 0 [MOD 3]) hm
    obtain ⟨x⟩ := hp
    refine ⟨⟨x.val.val, mem_fixedPoints.mpr fun c => ?_⟩, x.val.property⟩
    exact congrArg Subtype.val ((mem_fixedPoints.mp x.property) c)
  let choose (o : short) := (witness o).choose
  have hi : Function.Injective choose := by
    intro i j h
    apply Subtype.ext
    exact (orbitRel.Quotient.mem_orbit.mp (witness i).choose_spec).symm.trans
      ((congrArg (fun v : fixedPoints C E => (Quotient.mk'' v.val : Ω)) h).trans
        (orbitRel.Quotient.mem_orbit.mp (witness j).choose_spec))
  have hs := (Nat.card_le_card_of_injective choose hi).trans hfix
  let _ : Fintype long := Fintype.ofFinite _
  let inc (u : Σ i : long, i.val.orbit) : E := u.2.val
  have hinc : Function.Injective inc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hxy : x.val = y.val := h
    have he : i = j := Subtype.ext ((orbitRel.Quotient.mem_orbit.mp x.property).symm.trans
      ((congrArg (fun v : E => (Quotient.mk'' v : Ω)) hxy).trans
        (orbitRel.Quotient.mem_orbit.mp y.property)))
    subst j
    obtain rfl : x = y := Subtype.ext hxy
    rfl
  have hall := (Nat.card_le_card_of_injective inc hinc).trans hE
  rw [Nat.card_sigma] at hall
  simp only [show ∀ i : long, Nat.card i.val.orbit = 21 from fun i => i.property,
    sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] at hall
  exact card_invariant_sets_70_le hshape hs (by change Nat.card long ≤ 28; omega)

end Erdos1160
