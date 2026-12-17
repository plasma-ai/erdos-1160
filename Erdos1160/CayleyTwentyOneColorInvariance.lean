module

public import Erdos1160.CayleyTwentyOneColors

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Invariance of rooted color refinement under digraph automorphisms
-/

@[expose] public section

namespace Erdos1160

open Equiv Finset

/-- Refinement preserves invariance under a permutation that preserves the
adjacency and the current colors. -/
theorem cayley21Refine_invariant {adj : Fin 21 → Fin 21 → Bool} {color : Fin 21 → ℕ}
    (p : Perm (Fin 21)) (hAdj : ∀ x y, adj (p x) (p y) = adj x y)
    (hColor : ∀ x, color (p x) = color x) (x : Fin 21) :
    cayley21Refine adj color (p x) = cayley21Refine adj color x := by
  have hOut : (∑ y, if adj (p x) y then 5 ^ color y else 0) =
      ∑ y, if adj x y then 5 ^ color y else 0 := calc
    _ = ∑ y, if adj (p x) (p y) then 5 ^ color (p y) else 0 :=
      (Equiv.sum_comp p (fun y => if adj (p x) y then (5 : ℕ) ^ color y else 0)).symm
    _ = _ := Finset.sum_congr rfl fun y _ => by rw [hAdj, hColor]
  have hIn : (∑ y, if adj y (p x) then 5 ^ color y else 0) =
      ∑ y, if adj y x then 5 ^ color y else 0 := calc
    _ = ∑ y, if adj (p y) (p x) then 5 ^ color (p y) else 0 :=
      (Equiv.sum_comp p (fun y => if adj y (p x) then (5 : ℕ) ^ color y else 0)).symm
    _ = _ := Finset.sum_congr rfl fun y _ => by rw [hAdj, hColor]
  have hSig : cayley21Signature adj color (p x) = cayley21Signature adj color x := by
    simp only [cayley21Signature, hColor, hOut, hIn]
  unfold cayley21Refine
  rw [hSig]

/-- Every refinement round preserves invariance of the initial colors. -/
theorem cayley21ColorsFrom_invariant {adj : Fin 21 → Fin 21 → Bool} {seed : Fin 21 → ℕ}
    (p : Perm (Fin 21)) (hAdj : ∀ x y, adj (p x) (p y) = adj x y)
    (hSeed : ∀ x, seed (p x) = seed x) (r : ℕ) (x : Fin 21) :
    cayley21ColorsFrom adj seed r (p x) = cayley21ColorsFrom adj seed r x := by
  induction r generalizing x with
  | zero => exact hSeed x
  | succ r ih => exact cayley21Refine_invariant p hAdj ih x

/-- A digraph automorphism fixing zero preserves all colors computed from
that root. -/
theorem cayley21Colors_invariant {adj : Fin 21 → Fin 21 → Bool} (p : Perm (Fin 21))
    (hAdj : ∀ x y, adj (p x) (p y) = adj x y) (hRoot : p 0 = 0) (r : ℕ) (x : Fin 21) :
    cayley21Colors adj r (p x) = cayley21Colors adj r x := by
  apply cayley21ColorsFrom_invariant p hAdj _ r x
  intro y
  have h : p y = 0 ↔ y = 0 :=
    ⟨fun hy => p.injective (hy.trans hRoot.symm), fun hy => hy.symm ▸ hRoot⟩
  simp only [h]

/-- A union of color classes is closed under any permutation preserving
those colors. -/
theorem mem_cayley21ColorBlock_of_invariant {color : Fin 21 → ℕ} {B : List (Fin 21)}
    (hB : cayley21IsColorBlock color B = true) (p : Perm (Fin 21))
    (hp : ∀ x, color (p x) = color x) {x : Fin 21} (hx : x ∈ B) : p x ∈ B := by
  by_contra hn
  have hout : p x ∈ (List.finRange 21).filter (fun y => !B.contains y) := by
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simp [hn]
  have hncolor := List.all_eq_true.mp (List.all_eq_true.mp hB x hx) (p x) hout
  simp only [hp, bne_self_eq_false, Bool.false_eq_true] at hncolor

end Erdos1160

/-- info: 'Erdos1160.cayley21Colors_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cayley21Colors_invariant
