module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.NormalPrime
public import Erdos1160.OrderNinetySixSixteenSylowThree
public import Erdos1160.OrderNinetySixSylow

/-!
# Four families at order ninety-six

After removing the two split Sylow families, the symmetric quotient and
the fixed-point-free rotation cases account for the remaining classes.
-/

@[expose] public section

open Equiv CategoryTheory

namespace Erdos1160

/-- The order-ninety-six count is bounded by the two normal Sylow families,
the symmetric extensions by an order-four kernel, and the two fixed-free cases. -/
theorem g_ninety_six_le_sylow_counts :
    g 96 ≤ gWith HasNormalThree 96 +
      gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 96 +
      gWith (ExtensionOfKernelOrder 4 (Perm (Fin 4))) 96 + 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith HasNormalThree 96
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 96
  let C := classesWith (ExtensionOfKernelOrder 4 (Perm (Fin 4))) 96
  let D := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ Nat.card (Sylow 3 G) = 16) 96
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 96} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h3 : HasNormalThree G
    · exact Or.inl (Or.inl (Or.inl ⟨G, ⟨hG, h3⟩, rfl⟩))
    · by_cases h2 : HasNormalSylowTwo G
      · exact Or.inl (Or.inl (Or.inr ⟨G, ⟨hG, h2, h3⟩, rfl⟩))
      · let P : Sylow 3 G := Classical.choice inferInstance
        let Q : Sylow 2 G := Classical.choice inferInstance
        have hPcard : Nat.card P = 3 :=
          (sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 5) (by decide) hG).1
        have hP : ¬ (P : Subgroup G).Normal := fun hn => h3 ⟨P, hn, hPcard⟩
        have hQ : ¬ (Q : Subgroup G).Normal := fun hn => h2 ⟨Q, hn⟩
        rcases order_ninety_six_of_nonnormal_sylows hG P Q hP hQ with h | ⟨f, hf, hker⟩
        · exact Or.inr ⟨G, ⟨hG, h2, h⟩, rfl⟩
        · have he := extensionOfKernelOrder_of_quotient f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)
          rw [hker] at he
          exact Or.inl (Or.inr ⟨G, ⟨hG, he⟩, rfl⟩)
  have hfin : (((A ∪ B) ∪ C) ∪ D).Finite :=
    (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)).union
      (classesWith_finite _ _)
  have hD : D.ncard ≤ 2 := gWith_order_ninety_six_sixteen_sylow_three_le_two
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 96}).ncard ≤ A.ncard + B.ncard + C.ncard + 2
  calc
    _ ≤ (((A ∪ B) ∪ C) ∪ D).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ ((A ∪ B) ∪ C).ncard + D.ncard := Set.ncard_union_le _ _
    _ ≤ (A ∪ B).ncard + C.ncard + 2 := Nat.add_le_add (Set.ncard_union_le _ _) hD
    _ ≤ A.ncard + B.ncard + C.ncard + 2 := Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _

/-- info: 'Erdos1160.g_ninety_six_le_sylow_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_ninety_six_le_sylow_counts

end Erdos1160
