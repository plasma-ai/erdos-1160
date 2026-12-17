module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.CentralTwoCoordinates
public import Erdos1160.OrderEightEncoding

/-!
# Marked coordinates for groups of order sixteen

A binary character kills a central subgroup of order two. Quotienting by
that subgroup gives one of five order-eight tables. Fixed generator words
in the table give normalized extension coordinates and prescribed zeros.
-/

@[expose] public section

namespace Erdos1160

private theorem parentWords_eval : ∀ (i : Fin 5) (q : Fin 8),
    @List.prod (Fin 8) (orderEightParentGroup i).toMul (orderEightParentGroup i).toOne
      (parentWords i q) = q := by
  decide +kernel

private theorem parentWords_zero : ∀ i : Fin 5, parentWords i 0 = [] := by
  decide +kernel

private theorem parentWords_append : ∀ (i : Fin 5) (p : Fin 8 × Fin 8), p ∈ gaugeEdges i →
    parentWords i (parentMul i p.1 p.2) = parentWords i p.1 ++ parentWords i p.2 := by
  decide +kernel

/-- Every binary character of a group of order sixteen is a quotient character
in one of the five central extension coordinate systems. -/
theorem order_sixteen_marked_coordinates {H : Type} [Group H] [Finite H] (hH : Nat.card H = 16)
    (χ : H →* CentralTwo) :
    ∃ (i : Fin 5) (c : OrderEightParent i → OrderEightParent i → ZMod 2)
      (h : IsCentralTwoCocycle c) (γ : OrderEightParent i →* CentralTwo),
      (∀ p ∈ gaugeEdges i, c p.1 p.2 = 0) ∧
      ∃ e : @MulEquiv (OrderEightParent i × ZMod 2) H (centralTwoGroup c h).toMul ‹Group H›.toMul,
        ∀ x, χ (e x) = γ x.1 := by
  obtain ⟨Z, hZ, hcenter, hker⟩ := exists_central_two_le_ker_of_card_sixteen hH χ
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  have hQ : Nat.card (H ⧸ Z) = 8 := by
    have hp := Z.card_mul_index
    rw [hZ, hH, Z.index_eq_card] at hp
    omega
  obtain ⟨i, ⟨v⟩⟩ := order_eight_encoded_models (H ⧸ Z) hQ
  let S := centralTwoExtensionOfQuotient Z hZ v
  have hS : S.inl.range ≤ Subgroup.center H := by
    rw [centralTwoExtensionOfQuotient_range]
    exact hcenter
  obtain ⟨c, h, hz, e, he⟩ := centralTwo_coordinates_of_words S hS
      (fun q => parentWords i q) (parentWords_eval i) (parentWords_zero i)
  let γ : OrderEightParent i →* CentralTwo := (QuotientGroup.lift Z χ hker).comp v.symm.toMonoidHom
  refine ⟨i, c, h, γ, fun p hp => hz p.1 p.2 (parentWords_append i p hp), e, ?_⟩
  intro x
  have hx := he x
  change v (QuotientGroup.mk' Z (e x)) = x.1 at hx
  change χ (e x) = QuotientGroup.lift Z χ hker (v.symm x.1)
  rw [← hx, v.symm_apply_apply]
  rfl

end Erdos1160
