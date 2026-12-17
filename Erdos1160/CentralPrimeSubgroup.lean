module

public import Mathlib.GroupTheory.PGroup

/-!
# Central subgroups in finite p-groups

Conjugation on a normal subgroup gives a fixed-point count modulo the
underlying prime. Cauchy's theorem then gives a central subgroup of prime
order inside it.
-/

@[expose] public section

namespace Erdos1160

open MulAction

/-- A normal subgroup of order divisible by `p` in a finite `p`-group contains
a subgroup of order `p` central in the ambient group. -/
theorem exists_central_prime_le_normal {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (K : Subgroup G) [K.Normal]
    (hK : p ∣ Nat.card K) :
    ∃ Z : Subgroup G, Nat.card Z = p ∧ Z ≤ Subgroup.center G ∧ Z ≤ K := by
  have hfixed (x : K) :
      x ∈ fixedPoints (ConjAct G) K ↔ (x : G) ∈ Subgroup.center G := by
    change _ ↔ (x : G) ∈ (Subgroup.center G : Set G)
    rw [← ConjAct.fixedPoints_eq_center, mem_fixedPoints, mem_fixedPoints]
    refine forall_congr' fun g => ?_
    rw [← ConjAct.Subgroup.val_conj_smul g x]
    exact Subtype.ext_iff
  let e : fixedPoints (ConjAct G) K ≃ (K ⊓ Subgroup.center G : Subgroup G) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, (hfixed x.1).mp x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hfixed ⟨x.1, x.2.1⟩).mpr x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdiv : p ∣ Nat.card (K ⊓ Subgroup.center G : Subgroup G) := by
    rw [← Nat.card_congr e]
    exact Nat.modEq_zero_iff_dvd.mp
      (((hG.of_equiv ConjAct.toConjAct).card_modEq_card_fixedPoints K).symm.trans hK.modEq_zero_nat)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdiv
  refine ⟨Subgroup.zpowers (x : G), (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx),
    Subgroup.zpowers_le.mpr x.2.2, Subgroup.zpowers_le.mpr x.2.1⟩

/-- A binary character of a group of order sixteen has a central subgroup of
order two in its kernel. -/
theorem exists_central_two_le_ker_of_card_sixteen {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 16) (χ : G →* Multiplicative (ZMod 2)) :
    ∃ Z : Subgroup G, Nat.card Z = 2 ∧ Z ≤ Subgroup.center G ∧ Z ≤ χ.ker := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hrange : Nat.card χ.range ∣ 2 := by
    simpa only [htwo] using χ.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range χ
  have hker : 2 ∣ Nat.card χ.ker := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hrange with h | h <;> rw [h, hG] at hprod <;> omega
  exact exists_central_prime_le_normal (IsPGroup.of_card (show Nat.card G = 2 ^ 4 from hG)) χ.ker hker

/-- info: 'Erdos1160.exists_central_two_le_ker_of_card_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_central_two_le_ker_of_card_sixteen

end Erdos1160
