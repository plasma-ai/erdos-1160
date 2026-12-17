module

public import Erdos1160.FrattiniAutomorphism
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A cyclic order-four Frattini subgroup is fixed by an order-three automorphism
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A cyclic group of order four has two automorphisms. -/
theorem card_cyclicFour_mulAut : Nat.card (MulAut (Multiplicative (ZMod 4))) = 2 := by
  rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide +kernel

/-- An order-three automorphism fixes a cyclic Frattini subgroup of order four pointwise. -/
theorem rotation_fixes_cyclicFour_frattini {P : Type*} [Group P] [Finite P]
    (u : frattini P ≃* Multiplicative (ZMod 4)) (a : MulAut P) (ha : orderOf a = 3) :
    ∀ x : frattini P, a (x : P) = (x : P) := by
  let F := frattini P
  let b : MulAut F := (a.subgroupMap F).trans
    (MulEquiv.subgroupCongr (characteristic_iff_map_eq.mp (inferInstance : F.Characteristic) a))
  let : IsCyclic F := u.isCyclic.mpr inferInstance
  have hbcard : Nat.card (MulAut F) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr u.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide +kernel
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have hb3 : b ^ 3 = 1 := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change a (a (a (x : P))) = (x : P)
    exact congrArg (fun e : MulAut P => e (x : P)) ha3
  have hd2 : orderOf b ∣ 2 := hbcard ▸ orderOf_dvd_natCard b
  have hd3 : orderOf b ∣ 3 := orderOf_dvd_of_pow_eq_one hb3
  have hbo : orderOf b = 1 := Nat.dvd_one.mp (show orderOf b ∣ Nat.gcd 2 3 from Nat.dvd_gcd hd2 hd3)
  have hbe : b = 1 := orderOf_eq_one_iff.mp hbo
  intro x
  exact congrArg (fun e : MulAut F => (e x : P)) hbe

end Erdos1160

/-- info: 'Erdos1160.rotation_fixes_cyclicFour_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rotation_fixes_cyclicFour_frattini
