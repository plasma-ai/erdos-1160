module

public import Erdos1160.CyclicBinarySylowCount
public import Erdos1160.TwiceOddHigmanBudget

/-!
# The cyclic Sylow two contribution to the pointwise comparison
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The groups with a cyclic Sylow two-subgroup use at most one part in
128 of the comparison count at these cutoffs. -/
theorem mul_gWith_cyclicSylowTwo_le_g_two_pow {a q m : ℕ} (hq : Odd q) (ha : 2 ≤ a)
    (hnm : 2 ^ a * q ≤ 2 ^ m) (hm : 11 ≤ m) :
    128 * gWith HasCyclicSylowTwo (2 ^ a * q) ≤ g (2 ^ m) :=
  (Nat.mul_le_mul_left 128 (gWith_cyclicSylowTwo_le (by omega) hq)).trans
    (mul_sq_mul_g_odd_le_g_two_pow hq ha hnm hm)

/-- A budget of 127 parts in 128 for the groups with noncyclic Sylow
two-subgroups suffices for the pointwise comparison. -/
theorem g_le_g_two_pow_of_noncyclicSylowTwo_budget {a q m : ℕ} (hq : Odd q) (ha : 2 ≤ a)
    (hnm : 2 ^ a * q ≤ 2 ^ m) (hm : 11 ≤ m)
    (hcount : 128 * gWith (fun G => ¬ HasCyclicSylowTwo G) (2 ^ a * q) ≤
      127 * g (2 ^ m)) : g (2 ^ a * q) ≤ g (2 ^ m) := by
  have hcyclic := mul_gWith_cyclicSylowTwo_le_g_two_pow hq ha hnm hm
  have hsplit := g_eq_gWith_add_gWith HasCyclicSylowTwo
    (fun _ H ⟨e⟩ ⟨P, hP⟩ => by
      let T : Sylow 2 H := P.mapSurjective (f := e.toMonoidHom) e.surjective
      let : IsCyclic P := hP
      let f : P ≃* T := e.subgroupMap P
      exact ⟨T, isCyclic_of_surjective f f.surjective⟩) (2 ^ a * q)
  omega

end Erdos1160

/-- info: 'Erdos1160.mul_gWith_cyclicSylowTwo_le_g_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_gWith_cyclicSylowTwo_le_g_two_pow

/-- info: 'Erdos1160.g_le_g_two_pow_of_noncyclicSylowTwo_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_noncyclicSylowTwo_budget
