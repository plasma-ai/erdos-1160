module

public import Erdos1160.ElementaryExtensionChart

import Erdos1160.HigmanGroup
import Mathlib.Data.Finset.Sort

/-!
# Ordered words over a binary quotient

The quotient coordinate of an ordered lift word records membership in the
list of generators. Every binary vector therefore selects a unique word.
-/

@[expose] public section

namespace Erdos1160

open GroupExtension

private theorem ordered_lift_word_projection {E : Type*} [Group E] {d : ℕ}
    (π : E →* Multiplicative (Fin d → ZMod 2)) (x : Fin d → E)
    (hx : ∀ i, π (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (w : List (Fin d)) (hw : w.Pairwise (· < ·)) (j : Fin d) :
    (π (w.map x).prod).toAdd j = if j ∈ w then 1 else 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hw' := List.pairwise_cons.mp hw
    rw [List.map_cons, List.prod_cons, map_mul, hx i]
    change (Pi.single i 1 : Fin d → ZMod 2) j + (π (w.map x).prod).toAdd j =
      if j ∈ i :: w then 1 else 0
    simp only [ih hw'.2, List.mem_cons, Pi.single_apply]
    by_cases hji : j = i
    · subst j
      have hnot : i ∉ w := fun hi => (lt_irrefl i) (hw'.1 i hi)
      simp [hnot]
    · simp [hji]

private theorem ordered_lift_word_projection_bijective {E : Type*} [Group E] {d : ℕ}
    (π : E →* Multiplicative (Fin d → ZMod 2)) (x : Fin d → E)
    (hx : ∀ i, π (x i) = Multiplicative.ofAdd (Pi.single i 1)) :
    Function.Bijective (fun w : OrderedExtensionWords (Fin d) => π (w.1.map x).prod) := by
  constructor
  · intro w v h
    apply Subtype.ext
    apply w.2.eq_of_mem_iff v.2
    intro j
    have hj := congrArg (fun q : Multiplicative (Fin d → ZMod 2) => q.toAdd j) h
    change (π (w.1.map x).prod).toAdd j = (π (v.1.map x).prod).toAdd j at hj
    rw [ordered_lift_word_projection π x hx w.1 w.2, ordered_lift_word_projection π x hx v.1 v.2] at hj
    by_cases hw : j ∈ w.1 <;> by_cases hv : j ∈ v.1 <;> simp_all
  · intro q
    let I := Finset.univ.filter fun i : Fin d => q.toAdd i = 1
    let w : OrderedExtensionWords (Fin d) := ⟨I.sort, I.sortedLT_sort.pairwise⟩
    refine ⟨w, ?_⟩
    apply Multiplicative.toAdd.injective
    funext j
    rw [ordered_lift_word_projection π x hx w.1 w.2]
    have hmem : j ∈ w.1 ↔ q.toAdd j = 1 := by simp [w, I]
    rcases Higman.zmod_two_cases (q.toAdd j) with hj | hj <;> simp [hmem, hj]

/-- Lifts of the standard binary basis give bijective ordered-word coordinates. -/
theorem elementaryExtensionWord_bijective_of_binary_lifts {N E : Type*} [Group N] [Group E]
    {d : ℕ} (S : GroupExtension N E (Multiplicative (Fin d → ZMod 2))) (x : Fin d → E)
    (hx : ∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) :
    Function.Bijective (elementaryExtensionWord S x) := by
  let q := Equiv.ofBijective _ (ordered_lift_word_projection_bijective S.rightHom x hx)
  let s : S.Section := ⟨fun y => ((q.symm y).1.map x).prod, q.apply_symm_apply⟩
  let e := (Equiv.prodCongr (Equiv.refl N) q).trans s.coordinateEquiv
  have he : elementaryExtensionWord S x = (e : N × OrderedExtensionWords (Fin d) → E) := by
    funext p
    change S.inl p.1 * (p.2.1.map x).prod = S.inl p.1 * ((q.symm (q p.2)).1.map x).prod
    rw [q.symm_apply_apply]
  rw [he]
  exact e.bijective

end Erdos1160

/-- info: 'Erdos1160.elementaryExtensionWord_bijective_of_binary_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryExtensionWord_bijective_of_binary_lifts
