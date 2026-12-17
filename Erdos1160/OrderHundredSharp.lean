module

public import Erdos1160.OrderHundred
import all Erdos1160.OrderHundred
import Erdos1160.CyclicTwentyFiveKleinActions
import Erdos1160.CyclicTwentyFiveQuarticActions
import Erdos1160.OrderHundredCyclicPlaneActions
import Erdos1160.QuinaryKleinPlaneActions

/-!
# Counting the four split families at order one hundred

Each group of order one hundred splits over its normal Sylow five subgroup.
The two cyclic-kernel families contribute three and two models, and the
two elementary abelian kernel families contribute seven and four.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most sixteen isomorphism classes have order one hundred. -/
theorem g_hundred_le_sixteen : g 100 ≤ 16 := by
  obtain ⟨cyclicCyclic, hCC⟩ := exists_representatives_cyclic_twenty_five_cyclic_four_actions
  obtain ⟨cyclicKlein, hCK⟩ := exists_representatives_cyclic_twenty_five_klein_four_actions
  obtain ⟨planeCyclic, hPC⟩ := exists_representatives_quinary_plane_cyclic_four_actions
  obtain ⟨planeKlein, hPK⟩ := exists_representatives_quinary_plane_klein_four_actions
  let I := (Fin 3 ⊕ Fin 2) ⊕ (Fin 7 ⊕ Fin 4)
  let f : I → SplitModels := Sum.map (Sum.map cyclicCyclic cyclicKlein) (Sum.map planeCyclic planeKlein)
  let model := splitModel ∘ f
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 100} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := order_hundred_models G hG
    rcases i with ((φ | φ) | (φ | φ))
    · obtain ⟨j, ⟨u⟩⟩ := hCC φ
      let j' : I := .inl (.inl j)
      refine ⟨j', ((cls_eq_iff G (model j')).mpr ⟨?_⟩).symm⟩
      exact e.trans u
    · obtain ⟨j, ⟨u⟩⟩ := hCK φ
      let j' : I := .inl (.inr j)
      refine ⟨j', ((cls_eq_iff G (model j')).mpr ⟨?_⟩).symm⟩
      exact e.trans u
    · obtain ⟨j, ⟨u⟩⟩ := hPC φ
      let j' : I := .inr (.inl j)
      refine ⟨j', ((cls_eq_iff G (model j')).mpr ⟨?_⟩).symm⟩
      exact e.trans u
    · obtain ⟨j, ⟨u⟩⟩ := hPK φ
      let j' : I := .inr (.inr j)
      refine ⟨j', ((cls_eq_iff G (model j')).mpr ⟨?_⟩).symm⟩
      exact e.trans u
  calc
    g 100 ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 16 := by simp [I]

end Erdos1160

/-- info: 'Erdos1160.g_hundred_le_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_hundred_le_sixteen
