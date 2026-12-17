module

public import Erdos1160.Classes
import Erdos1160.OrderEightyOneAbelianQuotient
import Erdos1160.OrderEightyOneKernel
import Erdos1160.OrderEightyOneNonabelian

/-!
# An upper bound for the number of groups of order eighty-one

Every group of order eighty-one is a central extension of a group of order
twenty-seven by a cyclic group of order three. The abelian and nonabelian
quotient charts give finite families that cover the isomorphism classes.
-/

@[expose] public section

namespace Erdos1160

/-- At most 462 isomorphism classes have order eighty-one. -/
theorem g_eighty_one_le : g 81 ≤ 462 := by
  classical
  obtain ⟨f, hf⟩ := exists_orderEightyOneAbelianQuotientModels
  obtain ⟨h, hh⟩ := exists_orderEightyOneNonabelianQuotientModels
  let I := Fin 300 ⊕ (Fin 2 × Fin 3 × Fin 3 × Fin 3 × Fin 3)
  let model : I → FiniteGrp.{0} := Sum.elim f h
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 81} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨K, hK, hcentral⟩ := exists_central_order_three_of_card_eighty_one hG
    let : K.Normal := Subgroup.normal_of_le_center hcentral
    by_cases hab : ∀ a b : G ⧸ K, a * b = b * a
    · obtain ⟨i, hi⟩ := hf G K hG hK hcentral hab
      exact ⟨Sum.inl i, ((cls_eq_iff G _).mpr hi).symm⟩
    · obtain ⟨i, hi⟩ := hh G K hG hK hcentral hab
      exact ⟨Sum.inr i, ((cls_eq_iff G _).mpr hi).symm⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 81}).ncard ≤ 462
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 462 := by simp [I]

/-- The order-eighty-one count fits in the budget of 542. -/
theorem g_eighty_one_le_542 : g 81 ≤ 542 :=
  g_eighty_one_le.trans (by decide)

/-- info: 'Erdos1160.g_eighty_one_le_542' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_eighty_one_le_542

end Erdos1160
