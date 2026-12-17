module

public import Erdos1160.Classes
import all Erdos1160.OrderSeventyFive

/-!
# Two elementary kernel actions at order seventy-five
-/

@[expose] public section

namespace Erdos1160

/-- The elementary abelian Sylow five kernel has at most two action classes. -/
theorem g_seventy_five_le_three : g 75 ≤ 3 := by
  classical
  have hAut : ¬ 9 ∣ Nat.card (MulAut E25) := by
    rw [card_mulAut_elementary_twenty_five]
    decide
  obtain ⟨ψ, hψ⟩ := exists_three_action_representatives E25 hAut
  let (N : Type) [Group N] [Finite N] (φ : C3 →* MulAut N) : Finite (N ⋊[φ] C3) :=
    Finite.of_equiv (N × C3) SemidirectProduct.equivProd.symm
  let model : Unit ⊕ Bool → FiniteGrp.{0} :=
    Sum.elim (fun _ => FiniteGrp.of (C25 ⋊[(1 : C3 →* MulAut C25)] C3))
      (fun b => FiniteGrp.of (E25 ⋊[if b then ψ else 1] C3))
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 75} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_seventy_five_models G hG with h | ⟨φ, ⟨e⟩⟩
    · exact ⟨Sum.inl (), ((cls_eq_iff G _).2 h).symm⟩
    · obtain ⟨b, ⟨u⟩⟩ := hψ φ
      exact ⟨Sum.inr b, ((cls_eq_iff G _).2 ⟨e.trans u⟩).symm⟩
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Unit ⊕ Bool) := Finite.card_range_le _
    _ = _ := by simp

end Erdos1160

/-- info: 'Erdos1160.g_seventy_five_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seventy_five_le_three
