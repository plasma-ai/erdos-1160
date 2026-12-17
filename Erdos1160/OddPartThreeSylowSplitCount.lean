module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.PrimeActionConjugacy
public import Erdos1160.PrimeSubgroupCount

/-!
# Order-three split extensions over a chosen Sylow subgroup

Conjugacy moves every nontrivial action into a chosen Sylow three-subgroup of
the automorphism group. Reparametrizing the acting group leaves at most one
representative for each subgroup of order three.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- Each chosen Sylow three-subgroup gives at most one split extension
representative per order-three subgroup, together with the trivial action. -/
theorem normal_sylow_two_three_classes_le_of_sylow_three (a B : ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∃ S : Sylow 3 (MulAut P), (Nat.card S.toSubgroup + 1) / 2 ≤ B) :
    gWith HasNormalSylowTwo (3 * 2 ^ a) ≤ B * g (2 ^ a) := by
  apply normal_sylow_two_three_classes_le_of_representatives a B
  intro P hP
  obtain ⟨S, hS⟩ := hB P hP
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
    DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 3)
  have hC : Nat.card C = 3 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 3}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := three_subgroups_card_bound (G := S.toSubgroup)
  have hA : Nat.card A ≤ (Nat.card S.toSubgroup + 1) / 2 := by
    change Nat.card (Option {H : Subgroup S.toSubgroup // Nat.card H = 3}) ≤ _
    rw [Finite.card_option]
    omega
  exact hA.trans hS

/-- A bound on the orders of the Sylow three-subgroups of the automorphism
groups gives a uniform bound on the number of split extension classes. -/
theorem normal_sylow_two_three_classes_le_of_sylow_three_order (a B : ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∀ S : Sylow 3 (MulAut P), Nat.card S.toSubgroup ≤ B) :
    gWith HasNormalSylowTwo (3 * 2 ^ a) ≤ ((B + 1) / 2) * g (2 ^ a) := by
  apply normal_sylow_two_three_classes_le_of_sylow_three
  intro P hP
  let S : Sylow 3 (MulAut P) := default
  have hs := hB P hP S
  exact ⟨S, by omega⟩

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_three_classes_le_of_sylow_three_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_three_classes_le_of_sylow_three_order
