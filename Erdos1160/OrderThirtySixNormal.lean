module

public import Erdos1160.Classes
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.CyclicFourPlaneActions
import Erdos1160.CyclicNineFourActions
import Erdos1160.OrderFourAndSix
import Erdos1160.TernaryKleinActions
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Order thirty-six with a normal subgroup of order nine

Schur-Zassenhaus gives a complement of order four. The two models for
each subgroup order reduce the classification to four action families.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Four := Multiplicative (ZMod 4)
private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev PlaneGroup := Multiplicative (ZMod 3 × ZMod 3)

private theorem normal_nine_models (G : FiniteGrp.{0}) (hG : Nat.card G = 36)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 9) :
    (∃ φ : Four →* MulAut Nine, Nonempty (G ≃* Nine ⋊[φ] Four)) ∨
    (∃ φ : Klein →* MulAut Nine, Nonempty (G ≃* Nine ⋊[φ] Klein)) ∨
    (∃ φ : Four →* MulAut PlaneGroup, Nonempty (G ≃* PlaneGroup ⋊[φ] Four)) ∨
    (∃ φ : Klein →* MulAut PlaneGroup, Nonempty (G ≃* PlaneGroup ⋊[φ] Klein)) := by
  have hIdx : N.index = 4 := by
    have h := N.card_mul_index
    rw [hN, hG] at h
    omega
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hN, hIdx]
    decide
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQc : Nat.card Q = 4 := hQ.symm.index_eq_card.symm.trans hIdx
  let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
  rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with hCyclic | hElementary
  · obtain ⟨eN⟩ := hCyclic
    rcases order_four_models Q hQc with hFour | hKlein
    · obtain ⟨eQ⟩ := hFour
      exact Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' eN eQ)⟩⟩
    · obtain ⟨eQ⟩ := hKlein
      exact Or.inr (Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' eN eQ)⟩⟩)
  · obtain ⟨eN⟩ := hElementary
    rcases order_four_models Q hQc with hFour | hKlein
    · obtain ⟨eQ⟩ := hFour
      exact Or.inr (Or.inr (Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' eN eQ)⟩⟩))
    · obtain ⟨eQ⟩ := hKlein
      exact Or.inr (Or.inr (Or.inr ⟨_, ⟨e.trans (SemidirectProduct.congr' eN eQ)⟩⟩))

/-- At most thirty-eight isomorphism classes of groups of order thirty-six
have a normal subgroup of order nine. -/
theorem gWith_normal_nine_le_thirty_eight :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 36 ≤ 38 := by
  let (D : Type) [Group D] [Finite D] : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let (H D : Type) [Group H] [Finite H] [Group D] [Finite D] : Finite (H →* MulAut D) :=
    Finite.of_injective (fun φ : H →* MulAut D => (φ : H → MulAut D)) DFunLike.coe_injective
  let (H D : Type) [Group H] [Finite H] [Group D] [Finite D]
      (φ : H →* MulAut D) : Finite (D ⋊[φ] H) :=
    Finite.of_equiv (D × H) SemidirectProduct.equivProd.symm
  obtain ⟨rep, hrep⟩ := exists_representatives_ternary_plane_klein_actions
  let M := (Four →* MulAut Nine) ⊕ (Klein →* MulAut Nine) ⊕ (Four →* MulAut PlaneGroup) ⊕ Fin 12
  let model : M → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of (Nine ⋊[φ] Four)
    | Sum.inr (Sum.inl φ) => FiniteGrp.of (Nine ⋊[φ] Klein)
    | Sum.inr (Sum.inr (Sum.inl φ)) => FiniteGrp.of (PlaneGroup ⋊[φ] Four)
    | Sum.inr (Sum.inr (Sum.inr i)) => FiniteGrp.of (PlaneGroup ⋊[rep i] Klein)
  let P (G : FiniteGrp.{0}) : Prop := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 36 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, N, hNor, hN⟩, rfl⟩
    let : N.Normal := hNor
    rcases normal_nine_models G hG N hN with ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, ⟨e⟩⟩
    · exact ⟨Sum.inl φ, (cls_eq_iff G _).mpr h |>.symm⟩
    · exact ⟨Sum.inr (Sum.inl φ), (cls_eq_iff G _).mpr h |>.symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl φ)), (cls_eq_iff G _).mpr h |>.symm⟩
    · obtain ⟨i, ⟨f⟩⟩ := hrep φ
      exact ⟨Sum.inr (Sum.inr (Sum.inr i)), ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩
  change (classesWith P 36).ncard ≤ 38
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 38 := by
      simp only [M, Nat.card_sum, Nat.card_fin]
      have hCyclic : Nat.card (Four →* MulAut Nine) ≤ 2 := card_four_actions_on_cyclic_nine_le
      have hKlein : Nat.card (Klein →* MulAut Nine) ≤ 4 := card_klein_actions_on_cyclic_nine_le
      have hPlane : Nat.card (Four →* MulAut PlaneGroup) ≤ 20 :=
        card_cyclic_four_ternary_plane_actions_le
      omega

/-- info: 'Erdos1160.gWith_normal_nine_le_thirty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_nine_le_thirty_eight

end Erdos1160
