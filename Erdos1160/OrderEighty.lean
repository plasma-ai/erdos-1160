module

public import Erdos1160.OrderEightySylow
public import Erdos1160.OrderSixteenPrimeActions
import Erdos1160.OrderFortyEightNormalThree

/-!
# Groups of order eighty

If the Sylow five subgroup is normal, the normal-prime extension count applies.
Otherwise the Sylow two subgroup is normal. Its semidirect extensions by the
cyclic group of order five have at most two types for each kernel class.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- Each class of groups of order sixteen gives at most two classes of order
eighty whose Sylow two subgroup is normal. -/
theorem normal_sylow_two_eighty_classes_le : gWith HasNormalSylowTwo 80 ≤ 2 * g 16 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply normal_sylow_two_prime_classes_le_of_representatives 5 4 2 (by decide)
  intro P hP
  obtain ⟨ψ, hψ⟩ := exists_five_action_representatives P hP
  exact ⟨Bool, inferInstance, fun b => if b then ψ else 1, by simp, hψ⟩

/-- The two normal Sylow families bound the order-eighty count. -/
theorem g_eighty_le_eighteen_mul : g 80 ≤ 18 * g 16 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalPrime 5) 80
  let B := classesWith HasNormalSylowTwo 80
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 80} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_eighty_has_normal_sylow G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 16 * g 16 := normal_prime_classes_le 5 16 (by decide)
  have hB : B.ncard ≤ 2 * g 16 := normal_sylow_two_eighty_classes_le
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite (HasNormalPrime 5) 80).union (classesWith_finite HasNormalSylowTwo 80)
  calc
    g 80 ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ 16 * g 16 + 2 * g 16 := Nat.add_le_add hA hB
    _ = 18 * g 16 := (Nat.add_mul 16 2 (g 16)).symm

/-- At most two hundred fifty-two isomorphism classes have order eighty. -/
theorem g_eighty_le_two_hundred_fifty_two : g 80 ≤ 252 :=
  g_eighty_le_eighteen_mul.trans (Nat.mul_le_mul_left 18 g_sixteen_le_fourteen)

end Erdos1160

/-- info: 'Erdos1160.g_eighty_le_two_hundred_fifty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eighty_le_two_hundred_fifty_two
