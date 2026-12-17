module

public import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
# Counting a matching that swaps two marked orbits

Prescribing a base pair and a pair of nontrivial orbits reduces the remaining
matching to the complement of these four pieces.
-/

@[expose] public section

open Equiv Finset

namespace Erdos1160

abbrev FreeMatching (X : Type*) := {t : Perm X // t ^ 2 = 1 ∧ ∀ x, t x ≠ x}

private theorem card_freeMatching (X : Type*) [Finite X] {k : ℕ}
    (hX : Nat.card X = 2 * k) (hk : 0 < k) :
    Nat.card (FreeMatching X) ≤ (2 * k).factorial / (2 ^ k * k.factorial) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card X = 2 * k := Nat.card_eq_fintype_card.symm.trans hX
  let m : Multiset ℕ := Multiset.replicate k 2
  have ht (t : FreeMatching X) : t.val.cycleType = m := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hs : t.val.support.card = 2 * k := by
      rw [show t.val.support = Finset.univ from Finset.eq_univ_of_forall fun x =>
        Perm.mem_support.mpr (t.property.2 x), Finset.card_univ, hcard]
    have hh := Perm.cycleType_of_pow_prime_eq_one t.property.1
    have hsum := t.val.sum_cycleType
    rw [hh, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, hs] at hsum
    have hc : t.val.cycleType.card = k := by omega
    simpa only [m, hc] using hh
  let code (t : FreeMatching X) : {u : Perm X // u.cycleType = m} := ⟨t.val, ht t⟩
  have hi : Function.Injective code := fun _ _ he => Subtype.ext (congrArg (fun w : {u : Perm X // u.cycleType = m} => w.val) he)
  have he := Nat.card_le_card_of_injective code hi
  have hsum : m.sum = 2 * k := by simp [m, Multiset.sum_replicate, Nat.mul_comm]
  have hp : m.prod = 2 ^ k := Multiset.prod_replicate _ _
  have hset : m.toFinset = {2} := by ext x; simp [m, hk.ne']
  have hcnt : (∏ a ∈ m.toFinset, (m.count a).factorial) = k.factorial := by
    rw [hset, prod_singleton, Multiset.count_replicate_self]
  have hvalid : m.sum ≤ Fintype.card X ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨by rw [hsum, hcard], fun a ha => ?_⟩
    exact (Multiset.mem_replicate.mp ha).2.symm.le
  rw [Nat.card_eq_fintype_card (α := {u : Perm X // u.cycleType = m}),
    Fintype.card_subtype, Perm.card_of_cycleType, ite_eq_left hvalid, hsum, hp, hcnt, hcard,
    Nat.sub_self, Nat.factorial_zero, one_mul] at he
  exact he

/-- A matching that swaps a fixed base pair and takes one prescribed orbit to
another is determined by the bijection on the first orbit and the matching
on the complement. -/
theorem card_matchings_swapping_orbits_le {X : Type*} [Finite X]
    (a b : X) (A B : Set X) {h k : ℕ} (hk : 0 < k)
    (hA : Nat.card A = h) (hB : Nat.card B = h)
    (hrest : Nat.card (({a, b} ∪ (A ∪ B))ᶜ : Set X) = 2 * k) :
    Nat.card {t : FreeMatching X // t.val a = b ∧ ∀ x, x ∈ A ↔ t.val x ∈ B} ≤
      h.factorial * ((2 * k).factorial / (2 ^ k * k.factorial)) := by
  classical
  let D := {t : FreeMatching X // t.val a = b ∧ ∀ x, x ∈ A ↔ t.val x ∈ B}
  let R := (({a, b} ∪ (A ∪ B))ᶜ : Set X)
  let u (t : D) := t.val.val
  have hsq (t : D) (x : X) : u t (u t x) = x := by
    exact congrArg (fun f : Perm X => f x) (show u t * u t = 1 by
      simpa only [← pow_two] using t.val.property.1)
  have hab (t : D) : u t b = a := by rw [← t.property.1]; exact hsq t a
  have himg (t : D) (x : X) : x ∈ B ↔ u t x ∈ A := by
    have h := (t.property.2 (u t x)).symm
    change u t (u t x) ∈ B ↔ u t x ∈ A at h
    rwa [hsq] at h
  have hstable (t : D) (x : X) : u t x ∈ R ↔ x ∈ R := by
    have ha : u t x = a ↔ x = b := by rw [← hab t, (u t).injective.eq_iff]
    have hb : u t x = b ↔ x = a := by
      rw [← show u t a = b from t.property.1, (u t).injective.eq_iff]
    simp only [R, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [ha, hb, ← himg t x, ← t.property.2 x]
    tauto
  let bij (t : D) : A ≃ B :=
    { toFun := fun x => ⟨u t x.val, (t.property.2 _).mp x.property⟩
      invFun := fun x => ⟨u t x.val, (himg t _).mp x.property⟩
      left_inv := fun x => Subtype.ext (hsq t x.val)
      right_inv := fun x => Subtype.ext (hsq t x.val) }
  let rem (t : D) : FreeMatching R :=
    ⟨(u t).subtypePerm (hstable t), by
      constructor
      · apply Equiv.ext
        intro x
        exact Subtype.ext (hsq t x.val)
      · intro x he
        exact t.val.property.2 x.val (congrArg Subtype.val he)⟩
  let code (t : D) := (bij t, rem t)
  have hi : Function.Injective code := by
    intro t s he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change u t x = u s x
    by_cases ha : x = a
    · subst x
      exact t.property.1.trans s.property.1.symm
    by_cases hb : x = b
    · subst x
      exact (hab t).trans (hab s).symm
    by_cases hxA : x ∈ A
    · exact congrArg (fun v : (A ≃ B) × FreeMatching R => (v.1 ⟨x, hxA⟩).val) he
    by_cases hxB : x ∈ B
    · exact congrArg (fun v : (A ≃ B) × FreeMatching R => (v.1.symm ⟨x, hxB⟩).val) he
    have hx : x ∈ R := by simp [R, ha, hb, hxA, hxB]
    exact congrArg (fun v : (A ≃ B) × FreeMatching R => (v.2.val ⟨x, hx⟩).val) he
  let e : A ≃ B := (Finite.equivFin A).trans
    ((finCongr (hA.trans hB.symm)).trans (Finite.equivFin B).symm)
  have hcard : Nat.card (A ≃ B) = h.factorial := by
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl A) e.symm), Nat.card_perm, hA]
  have hle := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod, hcard] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (card_freeMatching R hrest hk))

end Erdos1160

/-- info: 'Erdos1160.card_matchings_swapping_orbits_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_matchings_swapping_orbits_le
