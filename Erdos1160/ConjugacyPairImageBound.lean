module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Erdos1160

/-- A second point with the same value doubles the minimum size of every fiber. -/
theorem two_mul_card_range_le_of_other_in_fiber {X Y : Type*} [Finite X]
    (f : X → Y) (h : ∀ x, ∃ y, y ≠ x ∧ f y = f x) :
    2 * Nat.card (Set.range f) ≤ Nat.card X := by
  classical
  let R := Set.range f
  let a (r : R) := r.property.choose
  have ha (r : R) : f (a r) = r.val := r.property.choose_spec
  let b (r : R) := (h (a r)).choose
  have hb (r : R) : b r ≠ a r ∧ f (b r) = r.val :=
    ⟨(h (a r)).choose_spec.1, (h (a r)).choose_spec.2.trans (ha r)⟩
  let j (s : R × Bool) : X := if s.2 then b s.1 else a s.1
  have hj (s : R × Bool) : f (j s) = s.1.val := by
    rcases s with ⟨r, t⟩
    cases t <;> simp [j, ha, hb]
  have hi : Function.Injective j := by
    rintro ⟨r,t⟩ ⟨u,v⟩ he
    have hru : r = u := Subtype.ext ((hj (r,t)).symm.trans ((congrArg f he).trans (hj (u,v))))
    subst u
    cases t <;> cases v <;> first | rfl | exact ((hb r).1 he).elim | exact ((hb r).1 he.symm).elim
  have hh := Nat.card_le_card_of_injective j hi
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl, Nat.mul_comm 2] using hh

end Erdos1160
