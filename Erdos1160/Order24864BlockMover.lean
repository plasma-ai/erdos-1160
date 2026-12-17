module

public import Erdos1160.Order24864BlockSigns

/-! # Commuting involutions on the 54 transposition blocks -/

@[expose] public section

open Equiv

namespace Erdos1160.Order24864

abbrev BlockPoints := Fin 4 ⊕ (Fin 54 × Bool)

def flip : BlockPoints → BlockPoints
  | .inl x => .inl x
  | .inr (i,b) => .inr (i,!b)

/-- The two free coordinates of a permutation commuting with the marked involution. -/
theorem block_coordinates (s : Perm BlockPoints) (hs : s ^ 2 = 1)
    (hfree : ∀ x, s x ≠ x) (hc : ∀ x, s (flip x) = flip (s x)) :
    ∃ (u : Perm (Fin 54)) (w : Fin 54 → Bool), u ^ 2 = 1 ∧
      (∀ i b, s (.inr (i,b)) = .inr (u i, b ^^ w i)) ∧
      (∀ i, w (u i) = w i) ∧ (∀ i, u i = i → w i = true) := by
  have hright (i : Fin 54) : ∃ (j : Fin 54) (b : Bool), s (.inr (i,false)) = .inr (j,b) := by
    rcases he : s (.inr (i,false)) with z | ⟨j,b⟩
    · have hh := hc (.inr (i,false))
      rw [he] at hh
      exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj (s.injective (hh.trans he.symm))))
    · exact ⟨j,b,rfl⟩
  choose j w hj using hright
  have hblock (i : Fin 54) (b : Bool) : s (.inr (i,b)) = .inr (j i, b ^^ w i) := by
    cases b with
    | false => simpa using hj i
    | true =>
      have hh := hc (.inr (i,false))
      rw [hj] at hh
      simpa [flip] using hh
  have hjj (i : Fin 54) : (j (j i), w i ^^ w (j i)) = (i,false) := by
    have hh : s (s (.inr (i,false))) = .inr (i,false) :=
      congrArg (fun f : Perm BlockPoints => f (.inr (i,false))) hs
    rw [hj, hblock] at hh
    exact Sum.inr.inj hh
  let u : Perm (Fin 54) := ⟨j,j,fun i => congrArg Prod.fst (hjj i),fun i => congrArg Prod.fst (hjj i)⟩
  refine ⟨u,w,?_,hblock,?_,?_⟩
  · ext1 i
    exact congrArg Prod.fst (hjj i)
  · intro i
    have hh := congrArg Prod.snd (hjj i)
    change (w i ^^ w (j i)) = false at hh
    change w (j i) = w i
    revert hh
    cases w i <;> cases w (j i) <;> decide
  · intro i hi
    cases hw : w i with
    | true => rfl
    | false =>
      exact (hfree (.inr (i,false)) ((hj i).trans (by rw [show j i = i from hi, hw]))).elim

end Erdos1160.Order24864
