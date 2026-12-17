module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open MulAction

namespace Erdos1160

/-- Group isomorphisms preserve the number of coordinatewise conjugation orbits. -/
theorem card_conj_tuple_orbits_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) (d : ℕ) :
    Nat.card (orbitRel.Quotient (ConjAct A) (Fin d → A)) =
      Nat.card (orbitRel.Quotient (ConjAct B) (Fin d → B)) := by
  let f := Equiv.piCongrRight (fun _ : Fin d => e.toEquiv)
  refine Nat.card_congr (Quotient.congr f ?_)
  intro x y
  simp only [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct a)), funext fun i => ?_⟩
    change e (ConjAct.ofConjAct a) * e (y i) * (e (ConjAct.ofConjAct a))⁻¹ = e (x i)
    have hi : ConjAct.ofConjAct a * y i * (ConjAct.ofConjAct a)⁻¹ = x i := congrFun ha i
    rw [← map_inv, ← map_mul, ← map_mul, hi]
  · rintro ⟨b, hb⟩
    refine ⟨ConjAct.toConjAct (e.symm (ConjAct.ofConjAct b)), funext fun i => ?_⟩
    apply e.injective
    change e (e.symm (ConjAct.ofConjAct b) * y i * (e.symm (ConjAct.ofConjAct b))⁻¹) = e (x i)
    have hi := congrFun hb i
    change ConjAct.ofConjAct b * e (y i) * (ConjAct.ofConjAct b)⁻¹ = e (x i) at hi
    simpa only [map_mul, map_inv, e.apply_symm_apply] using hi

end Erdos1160

/-- info: 'Erdos1160.card_conj_tuple_orbits_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_conj_tuple_orbits_congr
