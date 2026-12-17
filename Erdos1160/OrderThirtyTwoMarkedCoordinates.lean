module

public import Erdos1160.OrderThirtyTwoCentralKernel
public import Erdos1160.OrderFortyEightNormalThree
public import Erdos1160.OrderSixteenCocycleData

/-!
# Marked coordinates for groups of order thirty-two

Every binary character factors through a quotient by a central subgroup
of order two. An order-sixteen quotient model and its chosen generator
words give the extension coordinates. Above rank three the quotient
model can be chosen to be elementary abelian.
-/

@[expose] public section

namespace Erdos1160

/-- The quotient group attached to a cocycle certificate index. -/
abbrev OrderThirtyTwoQuotient (i : Fin 14) := OrderSixteenMarkedRep (orderSixteenCocycleParentId i)

private theorem orderSixteenCocycleParent_surjective :
    ∀ j : Fin 42, (∀ x : Fin 16, orderSixteenRepCharacter j x = 0) →
      ∃ i : Fin 14, orderSixteenCocycleParentId i = j := by
  decide +kernel

private theorem order_thirty_two_parent_of_quotient (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 16) : ∃ i, Nonempty (G ≃* OrderThirtyTwoQuotient i) := by
  obtain ⟨j, hj⟩ := order_sixteen_models G hG
  obtain ⟨i, hi⟩ := orderSixteenCocycleParent_surjective j.val j.property
  exact ⟨i, hi.symm ▸ hj⟩

private theorem orderSixteenGaugeWords_eval : ∀ (i : Fin 14) (q : Fin 16),
    @List.prod (Fin 16) (orderSixteenRepGroup (orderSixteenCocycleParentId i)).toMul
      (orderSixteenRepGroup (orderSixteenCocycleParentId i)).toOne (orderSixteenGaugeWords i q) = q := by
  decide +kernel

private theorem orderSixteenGaugeWords_zero : ∀ i : Fin 14, orderSixteenGaugeWords i 0 = [] := by
  decide +kernel

private theorem orderSixteenGaugeWords_append : ∀ (i : Fin 14) (e : Fin 16 × Fin 16), e ∈ orderSixteenGaugeEdges i →
    orderSixteenGaugeWords i (orderSixteenCocycleParentMul i e.1 e.2) =
      orderSixteenGaugeWords i e.1 ++ orderSixteenGaugeWords i e.2 := by
  decide +kernel

private theorem orderSixteenCocycleParent_of_squares_trivial : ∀ i : Fin 14,
    (∀ x : Fin 16, orderSixteenCocycleParentMul i x x = 0) → i = 7 := by
  decide +kernel

private theorem order_thirty_two_quotient_card {H : Type} [Group H] [Finite H] (hH : Nat.card H = 32)
    (Z : Subgroup H) [Z.Normal] (hZ : Nat.card Z = 2) : Nat.card (H ⧸ Z) = 16 := by
  have h := Z.card_mul_index
  rw [hZ, hH, Z.index_eq_card] at h
  omega

/-- A marked central extension of the chosen order-sixteen quotient has
prescribed zero entries in its cocycle and a character on the quotient. -/
theorem order_thirty_two_marked_coordinates_of_quotient {H : Type} [gH : Group H]
    (Z : Subgroup H) [Z.Normal] (hZ : Nat.card Z = 2) (hcenter : Z ≤ Subgroup.center H)
    (χ : H →* CentralTwo) (hker : Z ≤ χ.ker) (i : Fin 14) (v : H ⧸ Z ≃* OrderThirtyTwoQuotient i) :
    ∃ (c : OrderThirtyTwoQuotient i → OrderThirtyTwoQuotient i → ZMod 2)
      (hc : IsCentralTwoCocycle c) (γ : OrderThirtyTwoQuotient i →* CentralTwo),
      (∀ p ∈ orderSixteenGaugeEdges i, c p.1 p.2 = 0) ∧
      ∃ e : @MulEquiv (OrderThirtyTwoQuotient i × ZMod 2) H (centralTwoGroup c hc).toMul gH.toMul,
        ∀ x, χ (e x) = γ x.1 := by
  let S := centralTwoExtensionOfQuotient Z hZ v
  have hS : S.inl.range ≤ Subgroup.center H := by
    rw [centralTwoExtensionOfQuotient_range]
    exact hcenter
  obtain ⟨c, h, hz, e, he⟩ := centralTwo_coordinates_of_words S hS
    (fun q => orderSixteenGaugeWords i q) (orderSixteenGaugeWords_eval i) (orderSixteenGaugeWords_zero i)
  let γ : OrderThirtyTwoQuotient i →* CentralTwo := (QuotientGroup.lift Z χ hker).comp v.symm.toMonoidHom
  refine ⟨c, h, γ, fun p hp => hz p.1 p.2 (orderSixteenGaugeWords_append i p hp), e, ?_⟩
  intro x
  have hx := he x
  change v (QuotientGroup.mk' Z (e x)) = x.1 at hx
  change χ (e x) = QuotientGroup.lift Z χ hker (v.symm x.1)
  rw [← hx, v.symm_apply_apply]
  rfl

/-- Every binary character of a group of order thirty-two factors through
one of the fourteen quotient coordinates. -/
theorem order_thirty_two_marked_coordinates {H : Type} [gH : Group H] [Finite H] (hH : Nat.card H = 32)
    (χ : H →* CentralTwo) :
    ∃ (i : Fin 14) (c : OrderThirtyTwoQuotient i → OrderThirtyTwoQuotient i → ZMod 2)
      (hc : IsCentralTwoCocycle c) (γ : OrderThirtyTwoQuotient i →* CentralTwo),
      (∀ p ∈ orderSixteenGaugeEdges i, c p.1 p.2 = 0) ∧
      ∃ e : @MulEquiv (OrderThirtyTwoQuotient i × ZMod 2) H (centralTwoGroup c hc).toMul gH.toMul,
        ∀ x, χ (e x) = γ x.1 := by
  obtain ⟨Z, hZ, hcenter, hker⟩ := exists_central_two_le_ker_of_card_thirty_two hH χ
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  obtain ⟨i, ⟨v⟩⟩ := order_thirty_two_parent_of_quotient (H ⧸ Z) (order_thirty_two_quotient_card hH Z hZ)
  exact ⟨i, order_thirty_two_marked_coordinates_of_quotient Z hZ hcenter χ hker i v⟩

/-- Above rank three, an order-thirty-two group has central extension
coordinates over the elementary order-sixteen parent. -/
theorem order_thirty_two_high_rank_coordinates {H : Type} [gH : Group H] [Finite H] (hH : Nat.card H = 32)
    (hr : 4 ≤ Group.rank H) :
    ∃ (c : OrderThirtyTwoQuotient 7 → OrderThirtyTwoQuotient 7 → ZMod 2) (hc : IsCentralTwoCocycle c),
      (∀ p ∈ orderSixteenGaugeEdges 7, c p.1 p.2 = 0) ∧
      Nonempty (@MulEquiv (OrderThirtyTwoQuotient 7 × ZMod 2) H (centralTwoGroup c hc).toMul gH.toMul) := by
  obtain ⟨Z, hZ, hcenter, hsq⟩ := exists_central_two_containing_squares_of_order_thirty_two_rank_ge_four hH hr
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  obtain ⟨i, ⟨v⟩⟩ := order_thirty_two_parent_of_quotient (H ⧸ Z) (order_thirty_two_quotient_card hH Z hZ)
  have hv (x : Fin 16) : orderSixteenCocycleParentMul i x x = 0 := by
    obtain ⟨q, hq⟩ := v.surjective (x : OrderThirtyTwoQuotient i)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Z q
    have hq2 : QuotientGroup.mk' Z y * QuotientGroup.mk' Z y = 1 := by
      rw [← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 (by simpa only [sq] using hsq y)
    have hm := v.map_mul (QuotientGroup.mk' Z y) (QuotientGroup.mk' Z y)
    change (v (QuotientGroup.mk' Z y * QuotientGroup.mk' Z y) : Fin 16) =
      orderSixteenCocycleParentMul i (v (QuotientGroup.mk' Z y)) (v (QuotientGroup.mk' Z y)) at hm
    have hOne : (v 1 : Fin 16) = (0 : Fin 16) := v.map_one
    rw [hq2, hOne, hq] at hm
    exact hm.symm
  have hi := orderSixteenCocycleParent_of_squares_trivial i hv
  subst i
  obtain ⟨c, hc, _, hg, f, _⟩ :=
    order_thirty_two_marked_coordinates_of_quotient Z hZ hcenter (1 : H →* CentralTwo) (by simp) 7 v
  exact ⟨c, hc, hg, ⟨f⟩⟩

end Erdos1160
