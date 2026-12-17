module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Bounded edge sets in a permutation action with two orbit sizes
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

private theorem card_small_subsets_le (L : Type*) [Finite L] {b : ℕ} :
    Nat.card {S : Finset L // S.card ≤ b} ≤ (Nat.card L + 1) ^ b := by
  classical
  let T := {S : Finset L // S.card ≤ b}
  let code (S : T) (j : Fin b) : Option L :=
    if h : j.val < Nat.card S.val then some (((Finite.equivFin S.val).symm ⟨j.val, h⟩).val)
    else none
  have recovers (S : T) (u : L) : u ∈ S.val ↔ ∃ j : Fin b, code S j = some u := by
    constructor
    · intro hu
      let k := Finite.equivFin S.val ⟨u, hu⟩
      have hc : Nat.card S.val = S.val.card := by simp [Nat.card_eq_fintype_card]
      let j : Fin b := ⟨k.val, k.isLt.trans_le (hc ▸ S.property)⟩
      refine ⟨j, ?_⟩
      simp only [code, j, dite_eq_left k.isLt]
      exact congrArg (fun a : S.val => some a.val) ((Finite.equivFin S.val).symm_apply_apply ⟨u, hu⟩)
    · rintro ⟨j, hj⟩
      unfold code at hj
      split at hj
      · exact Option.some.inj hj ▸ ((Finite.equivFin S.val).symm _).property
      · cases hj
  have hi : Function.Injective code := by
    intro S T h
    apply Subtype.ext
    ext u
    rw [recovers, recovers, h]
  have h := Nat.card_le_card_of_injective code hi
  rwa [Nat.card_fun, Finite.card_option, Nat.card_fin] at h

/-- An invariant choice with at most three long orbits is encoded by short-orbit bits
and three long-orbit labels, each of which may be empty. -/
theorem card_orbit_selections_le {I : Type*} [Finite I] (w : I → ℕ)
    (hw : ∀ i, w i = 7 ∨ w i = 21)
    (hs : Nat.card {i // w i = 7} ≤ 10) (hl : Nat.card {i // w i = 21} ≤ 28) :
    Nat.card {s : Finset I // (∑ i ∈ s, w i) ≤ 70} ≤ 2 ^ 10 * 29 ^ 3 := by
  classical
  let S := {i // w i = 7}
  let L := {i // w i = 21}
  let _ : Fintype S := Fintype.ofFinite _
  let _ : Fintype L := Fintype.ofFinite _
  let D := {s : Finset I // (∑ i ∈ s, w i) ≤ 70}
  let short (s : D) : Finset S := univ.filter fun i => i.val ∈ s.val
  let long (s : D) : Finset L := univ.filter fun i => i.val ∈ s.val
  have hlong (s : D) : (long s).card ≤ 3 := by
    let incl : L ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : (long s).map incl ⊆ s.val := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    have hsum : (long s).card * 21 ≤ ∑ i ∈ s.val, w i := by
      calc
        _ = ∑ j ∈ long s, w j.val := by simp [show ∀ j : L, w j.val = 21 from fun j => j.property]
        _ = ∑ i ∈ (long s).map incl, w i := by rw [sum_map]; rfl
        _ ≤ _ := sum_le_sum_of_subset hsub
    have := s.property
    omega
  let code (s : D) : Finset S × {l : Finset L // l.card ≤ 3} := ⟨short s, ⟨long s, hlong s⟩⟩
  have hi : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    ext i
    rcases hw i with h7 | h21
    · have he := congrArg (fun c : Finset S × {l : Finset L // l.card ≤ 3} => (⟨i, h7⟩ : S) ∈ c.1) h
      exact Iff.of_eq (by simpa [code, short] using he)
    · have he := congrArg (fun c : Finset S × {l : Finset L // l.card ≤ 3} => (⟨i, h21⟩ : L) ∈ c.2.val) h
      exact Iff.of_eq (by simpa [code, long] using he)
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod] at h
  have hshort : Nat.card (Finset S) ≤ 2^10 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, ← Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right (by decide) hs
  have hl' : Nat.card L ≤ 28 := hl
  exact h.trans (Nat.mul_le_mul hshort ((card_small_subsets_le L).trans
    (Nat.pow_le_pow_left (by omega : Nat.card L + 1 ≤ 29) 3)))

/-- A union of orbits corresponds to a selection with the same total weight. -/
theorem card_invariant_sets_70_le {B E : Type*} [Group B] [Finite E] [MulAction B E]
    (hshape : ∀ o : orbitRel.Quotient B E, Nat.card o.orbit = 7 ∨ Nat.card o.orbit = 21)
    (hshort : Nat.card {o : orbitRel.Quotient B E // Nat.card o.orbit = 7} ≤ 10)
    (hlong : Nat.card {o : orbitRel.Quotient B E // Nat.card o.orbit = 21} ≤ 28) :
    Nat.card {S : Set E // S.ncard ≤ 70 ∧ ∀ (g : B) (x : E), x ∈ S → g • x ∈ S} ≤
      2 ^ 10 * 29 ^ 3 := by
  classical
  let Ω := orbitRel.Quotient B E
  let _ : Fintype Ω := Fintype.ofFinite _
  let D := {S : Set E // S.ncard ≤ 70 ∧ ∀ (g : B) (x : E), x ∈ S → g • x ∈ S}
  let w (o : Ω) := Nat.card o.orbit
  let select (S : D) := univ.filter fun o : Ω => o.out ∈ S.val
  have hiff (S : D) {o : Ω} {x : E} (hx : x ∈ o.orbit) : x ∈ S.val ↔ o.out ∈ S.val := by
    rw [orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'] at hx
    obtain ⟨g, hg⟩ := hx
    constructor
    · intro h
      have hh := S.property.2 g⁻¹ x h
      rwa [← hg, inv_smul_smul] at hh
    · intro h
      exact hg ▸ S.property.2 g o.out h
  have hcost (S : D) : ∑ o ∈ select S, w o ≤ 70 := by
    let aux := Σ o : (select S), o.val.orbit
    let inc (v : aux) : S.val := ⟨v.2.val, (hiff S v.2.property).2 (mem_filter.mp v.1.property).2⟩
    have hi : Function.Injective inc := by
      rintro ⟨o, x⟩ ⟨p, y⟩ h
      have hxy : x.val = y.val := congrArg (fun z : S.val => z.val) h
      have ho := (orbitRel.Quotient.mem_orbit.mp x.property).symm.trans
        ((congrArg (fun v : E => (Quotient.mk'' v : Ω)) hxy).trans (orbitRel.Quotient.mem_orbit.mp y.property))
      obtain rfl : o = p := Subtype.ext ho
      obtain rfl : x = y := Subtype.ext hxy
      rfl
    have h := (Nat.card_le_card_of_injective inc hi).trans S.property.1
    change Nat.card (Σ o : (select S), o.val.orbit) ≤ 70 at h
    rw [Nat.card_sigma] at h
    rw [← Finset.sum_coe_sort]
    exact h
  let code (S : D) := (⟨select S, hcost S⟩ : {s : Finset Ω // (∑ o ∈ s, w o) ≤ 70})
  have hi : Function.Injective code := by
    intro S T h
    apply Subtype.ext
    ext x
    let o : Ω := Quotient.mk'' x
    have hx : x ∈ o.orbit := orbitRel.Quotient.mem_orbit.mpr rfl
    have hh := congrArg (fun c : {s : Finset Ω // (∑ o ∈ s, w o) ≤ 70} => o ∈ c.val) h
    rw [hiff S hx, hiff T hx]
    exact Iff.of_eq (by simpa [code, select] using hh)
  exact (Nat.card_le_card_of_injective code hi).trans (card_orbit_selections_le w hshape hshort hlong)

end Erdos1160
