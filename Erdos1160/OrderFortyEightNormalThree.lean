module

public import Erdos1160.NormalThreeMarkedCover
public import Erdos1160.OrderSixteenMarkedCoordinates
public import Erdos1160.OrderSixteenMarkedCover
import Erdos1160.OrderEightCocycleClosure

/-!
# Normal Sylow-three groups of order forty-eight

A normal subgroup of order three splits over a complement of order
sixteen. The certified representative list covers each complement with
its induced binary character.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The carrier of an order-sixteen group in the marked representative list. -/
def OrderSixteenMarkedRep (_ : Fin 42) : Type := Fin 16

instance (j : Fin 42) : Group (OrderSixteenMarkedRep j) := orderSixteenRepGroup j

instance (j : Fin 42) : Finite (OrderSixteenMarkedRep j) := inferInstanceAs (Finite (Fin 16))

/-- The character attached to a marked representative. -/
def orderSixteenMarkedCharacter (j : Fin 42) : OrderSixteenMarkedRep j →* CentralTwo where
  toFun x := Multiplicative.ofAdd (orderSixteenRepCharacter j x)
  map_one' := congrArg Multiplicative.ofAdd (orderSixteenRepCharacter_one j)
  map_mul' x y := congrArg Multiplicative.ofAdd (orderSixteenRepCharacter_mul j x y)

/-- The marked representatives cover every group of order sixteen with a binary character. -/
theorem order_sixteen_marked_cover (H : Type) [Group H] [Finite H] (hH : Nat.card H = 16)
    (χ : H →* CentralTwo) :
    ∃ j, ∃ e : H ≃* OrderSixteenMarkedRep j, ∀ x, orderSixteenMarkedCharacter j (e x) = χ x := by
  obtain ⟨i, c, hc, γ, hg, e, he⟩ := order_sixteen_marked_coordinates hH χ
  have hcode := cocycle_code_complete i c hc.1 hc.2.1 hc.2.2 hg
  have hγ (a b : Fin 8) : (γ (parentMul i a b : OrderEightParent i)).toAdd =
      (γ (a : OrderEightParent i)).toAdd + (γ (b : OrderEightParent i)).toAdd :=
    congrArg Multiplicative.toAdd (γ.map_mul (a : OrderEightParent i) (b : OrderEightParent i))
  obtain ⟨j, f, hf⟩ := order_sixteen_marked_models i (fun q => (γ (q : OrderEightParent i)).toAdd)
    hγ c hcode hc
  let : Mul (OrderEightParent i × ZMod 2) := (centralTwoGroup c hc).toMul
  let : Mul (Fin 16) := (orderSixteenRepGroup j).toMul
  let f' : (OrderEightParent i × ZMod 2) ≃* OrderSixteenMarkedRep j := f
  refine ⟨j, e.symm.trans f', ?_⟩
  intro x
  exact (congrArg Multiplicative.ofAdd (hf (e.symm x))).trans
    (by simpa only [e.apply_symm_apply, ofAdd_toAdd] using (he (e.symm x)).symm)

/-- Indices whose marked representative has the trivial character. -/
abbrev OrderSixteenRepIndex := {j : Fin 42 // ∀ x : Fin 16, orderSixteenRepCharacter j x = 0}

theorem card_orderSixteenRepIndex : Nat.card OrderSixteenRepIndex = 14 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- Restricting to trivial characters covers all groups of order sixteen with fourteen models. -/
theorem order_sixteen_models (H : Type) [Group H] [Finite H] (hH : Nat.card H = 16) :
    ∃ j : OrderSixteenRepIndex, Nonempty (H ≃* OrderSixteenMarkedRep j.1) := by
  obtain ⟨j, e, h⟩ := order_sixteen_marked_cover H hH 1
  have htrivial (y : Fin 16) : orderSixteenRepCharacter j y = 0 := by
    obtain ⟨x, hx⟩ := e.surjective (y : OrderSixteenMarkedRep j)
    have hh := congrArg Multiplicative.toAdd (h x)
    change orderSixteenRepCharacter j (e x) = 0 at hh
    rw [hx] at hh
    exact hh
  exact ⟨⟨j, htrivial⟩, ⟨e⟩⟩

/-- At most fourteen isomorphism classes of groups have order sixteen. -/
theorem g_sixteen_le_fourteen : g 16 ≤ 14 := by
  let code (j : OrderSixteenRepIndex) := cls (FiniteGrp.of (OrderSixteenMarkedRep j.1))
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 16} ⊆ Set.range code := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨j, h⟩ := order_sixteen_models G hG
    exact ⟨j, ((cls_eq_iff G _).2 h).symm⟩
  calc
    g 16 ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card OrderSixteenRepIndex := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 14 := card_orderSixteenRepIndex

/-- At most forty-two groups of order forty-eight have a normal Sylow three subgroup. -/
theorem normal_three_forty_eight_classes_le : gWith HasNormalThree 48 ≤ 42 :=
  normal_three_forty_eight_classes_le_of_marked_cover
    (fun j => FiniteGrp.of (OrderSixteenMarkedRep j)) orderSixteenMarkedCharacter order_sixteen_marked_cover

end Erdos1160

/-- info: 'Erdos1160.normal_three_forty_eight_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_forty_eight_classes_le


/-- info: 'Erdos1160.g_sixteen_le_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_sixteen_le_fourteen
