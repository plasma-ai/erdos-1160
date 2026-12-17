module

public import Erdos1160.SylowDisjointFixedPoints
public import Erdos1160.FortyTwoOrbitProfiles

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

noncomputable def fortyTwoThreeMark (A : FiniteGrp.{0}) : A := by
  classical
  exact if h : ∃ u : A, orderOf u = 3 then h.choose else 1

theorem orderOf_fortyTwoThreeMark (A : FiniteGrp.{0}) (ha : Nat.card A = 42) :
    orderOf (fortyTwoThreeMark A) = 3 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := exists_prime_orderOf_dvd_card' (G := A) 3 (by rw [ha]; decide)
  simpa only [fortyTwoThreeMark,dite_eq_left h] using h.choose_spec

theorem fixed_fortyTwoThreeMark_le (A : FiniteGrp.{0}) (ha : Nat.card A = 42)
    (h3 : Nat.card (Sylow 3 A) = 7) (X : Type) [Finite X] [MulAction A X]
    (h56 : Nat.card X ≤ 56) (hx : ∀ x : X, ¬ 7 ∣ Nat.card (stabilizer A x)) :
    Nat.card (Function.fixedPoints (toPermHom A X (fortyTwoThreeMark A))) ≤ 8 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := fortyTwoThreeMark A
  let D := zpowers a
  have hD : Nat.card D = 3 := (Nat.card_zpowers a).trans (orderOf_fortyTwoThreeMark A ha)
  let R := (IsPGroup.of_card (p := 3) (n := 1) hD).toSylow (show ¬ 3 ∣ D.index by rw [index_eq_card_div,ha,hD]; decide)
  have h := card_sylow_mul_fixedPoints_le R (fun x => unique_three_of_seven_free_stabilizer ha (hx x))
  have he : Function.fixedPoints (toPermHom A X a) = fixedPoints R X := by
    ext x
    constructor
    · intro hx
      have hle : D ≤ stabilizer A x := zpowers_le.mpr hx
      exact mem_fixedPoints.mpr (fun r => hle r.property)
    · intro hx
      exact mem_fixedPoints.mp hx (⟨a,mem_zpowers a⟩ : R)
  rw [← he,h3] at h
  change Nat.card (Function.fixedPoints (toPermHom A X a)) ≤ 8
  omega

end Erdos1160
