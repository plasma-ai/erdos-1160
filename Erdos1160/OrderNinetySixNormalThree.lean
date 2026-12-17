module

public import Erdos1160.OrderThirtyTwoOrbitModels
public import Erdos1160.OrderSixteenCocycleClosure
public import Erdos1160.NormalThreeTwoPowerMarkedCover

/-!
# Order ninety-six with a normal Sylow three subgroup

The marked orbit representatives cover all order-thirty-two complements
and binary actions. The trivial marks also give an ordinary group count,
and the elementary quotient accounts for the groups of higher rank.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private def encodeState (i : Fin 14) (k : Fin (2 ^ orderSixteenCocycleRank i))
    (j : Fin (order16CharCount i)) : OrderThirtyTwoState i := by
  refine ⟨k.val * order16CharCount i + j.val, ?_⟩
  rw [order32PackedOrbitForest_stateCount, order32OrbitCocycleRank_eq]
  have hj := j.isLt
  have hk := Nat.mul_le_mul_right (order16CharCount i) (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at hk
  omega

private theorem encodeState_assignment (i : Fin 14) (k : Fin (2 ^ orderSixteenCocycleRank i))
    (j : Fin (order16CharCount i)) : order32StateAssignment (encodeState i k j) = k.val := by
  change (k.val * order16CharCount i + j.val) / order16CharCount i = k.val
  rw [Nat.mul_comm k.val, Nat.mul_add_div (order16CharCount_pos i), Nat.div_eq_of_lt j.isLt, add_zero]

private theorem encodeState_charIndex (i : Fin 14) (k : Fin (2 ^ orderSixteenCocycleRank i))
    (j : Fin (order16CharCount i)) : order32StateCharIndex (encodeState i k j) = j.val := by
  change (k.val * order16CharCount i + j.val) % order16CharCount i = j.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem marked_root_of_coordinates {H : Type} [gH : Group H] (i : Fin 14) (χ : H →* CentralTwo)
    (c : OrderThirtyTwoQuotient i → OrderThirtyTwoQuotient i → ZMod 2) (hc : IsCentralTwoCocycle c)
    (γ : OrderThirtyTwoQuotient i →* CentralTwo)
    (hg : ∀ p ∈ orderSixteenGaugeEdges i, c p.1 p.2 = 0)
    (e : @MulEquiv (OrderThirtyTwoQuotient i × ZMod 2) H (centralTwoGroup c hc).toMul gH.toMul)
    (he : ∀ x, χ (e x) = γ x.1) (j : Fin (order16CharCount i))
    (hj : ∀ a : Fin 16, order16Char i j.val a = (γ (a : OrderThirtyTwoQuotient i)).toAdd) :
    ∃ o : Fin (order32MarkedRootList i).length,
      let r := order32OrbitRepresentative i o
      (j.val = 0 ↔ order32StateCharIndex r = 0) ∧
      ∃ f : H ≃* OrderThirtyTwoStateModel r, ∀ x, order32StateCharacter r (f x) = χ x := by
  obtain ⟨k, hk⟩ := order_sixteen_cocycle_complete i c hc.1 hc.2.1 hc.2.2 hg
  have hceq : c = order32Cocycle i k.val := funext fun a => funext fun b => hk a b
  subst c
  let s := encodeState i k j
  have hf : ∃ f : H ≃* OrderThirtyTwoStateModel s,
      ∀ x, order32StateCharacter s (f x) = χ x := by
    change ∃ f : H ≃* OrderThirtyTwoModel i (order32StateAssignment s),
      ∀ x, Multiplicative.ofAdd (order16Char i (order32StateCharIndex s) (f x).1) = χ x
    rw [encodeState_assignment, encodeState_charIndex]
    let : Mul (OrderThirtyTwoQuotient i × ZMod 2) :=
      (centralTwoGroup (order32Cocycle i k.val) hc).toMul
    let f : H ≃* OrderThirtyTwoModel i k.val := e.symm
    refine ⟨f, fun x => ?_⟩
    have hm := congrArg Multiplicative.ofAdd (hj (f x).1)
    refine hm.trans ((ofAdd_toAdd (γ (f x).1)).trans ?_)
    exact (he (e.symm x)).symm.trans (congrArg χ (e.apply_symm_apply x))
  obtain ⟨f, hf⟩ := hf
  obtain ⟨o, ho, e', he'⟩ := order32_state_model_root i s
  refine ⟨o, ?_, f.trans e', fun x => (he' (f x)).trans (hf x)⟩
  simpa only [s, encodeState_charIndex] using ho

private def rootModel (j : Order32MarkedRootIndex) : FiniteGrp.{0} :=
  FiniteGrp.of (OrderThirtyTwoStateModel (order32OrbitRepresentative j.1 j.2))

private def rootCharacter (j : Order32MarkedRootIndex) : rootModel j →* CentralTwo :=
  order32StateCharacter (order32OrbitRepresentative j.1 j.2)

private theorem order_thirty_two_marked_root_cover (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 32) (χ : H →* CentralTwo) :
    ∃ j : Order32MarkedRootIndex, ∃ e : H ≃* rootModel j, ∀ x, rootCharacter j (e x) = χ x := by
  obtain ⟨i, c, hc, γ, hg, e, he⟩ := order_thirty_two_marked_coordinates hH χ
  let f (a : Fin 16) := (γ (a : OrderThirtyTwoQuotient i)).toAdd
  have h0 : f 0 = 0 := congrArg Multiplicative.toAdd γ.map_one
  have hm (a b : Fin 16) : f (orderSixteenCocycleParentMul i a b) = f a + f b :=
    congrArg Multiplicative.toAdd (γ.map_mul (a : OrderThirtyTwoQuotient i) (b : OrderThirtyTwoQuotient i))
  obtain ⟨j, hj⟩ := order16Char_complete i f h0 hm
  obtain ⟨o, _, e', he'⟩ := marked_root_of_coordinates i χ c hc γ hg e he j (fun a => (hj a).symm)
  exact ⟨⟨i, o⟩, e', he'⟩

/-- At most 381 classes at order ninety-six have a normal Sylow three subgroup. -/
theorem normal_three_ninety_six_classes_le : gWith HasNormalThree 96 ≤ 381 :=
  (normal_three_two_power_classes_le_of_marked_cover (a := 5)
    rootModel rootCharacter order_thirty_two_marked_root_cover).trans_eq card_order32MarkedRootIndex

/-- The unmarked roots cover the groups of order thirty-two. -/
theorem order_thirty_two_unmarked_root_cover (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 32) :
    ∃ j : Order32UnmarkedRootIndex,
      Nonempty (G ≃* OrderThirtyTwoStateModel (order32OrbitRepresentative j.val.1 j.val.2)) := by
  let χ : G →* CentralTwo := 1
  obtain ⟨i, c, hc, γ, hg, e, he⟩ := order_thirty_two_marked_coordinates hG χ
  have hγ (q : Fin 16) : (γ (q : OrderThirtyTwoQuotient i)).toAdd = 0 :=
    (congrArg Multiplicative.toAdd (he (q, 0))).symm
  let j : Fin (order16CharCount i) := ⟨0, order16CharCount_pos i⟩
  have hj (q : Fin 16) : order16Char i j.val q = (γ (q : OrderThirtyTwoQuotient i)).toAdd := by
    rw [hγ]
    exact order16Char_zero_index i q
  obtain ⟨o, hz, e', _⟩ := marked_root_of_coordinates i χ c hc γ hg e he j hj
  exact ⟨⟨⟨i, o⟩, hz.mp rfl⟩, ⟨e'⟩⟩

/-- At most 95 isomorphism classes of groups have order thirty-two. -/
theorem g_thirty_two_le_ninety_five : g 32 ≤ 95 := by
  let code (j : Order32UnmarkedRootIndex) := cls (rootModel j.val)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 32} ⊆ Set.range code := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨j, ⟨e⟩⟩ := order_thirty_two_unmarked_root_cover G hG
    exact ⟨j, ((cls_eq_iff G _).2 ⟨e⟩).symm⟩
  calc
    g 32 ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card Order32UnmarkedRootIndex := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 95 := card_order32UnmarkedRootIndex

/-- The elementary quotient roots cover order-thirty-two groups of rank at least four. -/
theorem order_thirty_two_high_rank_unmarked_root_cover (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 32) (hR : 4 ≤ Group.rank G) :
    ∃ j : Order32ElementaryUnmarkedRootIndex,
      Nonempty (G ≃* OrderThirtyTwoStateModel (order32OrbitRepresentative 7 j.val)) := by
  obtain ⟨c, hc, hg, ⟨e⟩⟩ := order_thirty_two_high_rank_coordinates hG hR
  let j : Fin (order16CharCount 7) := ⟨0, order16CharCount_pos 7⟩
  have hj (q : Fin 16) : order16Char 7 j.val q = ((1 : OrderThirtyTwoQuotient 7 →* CentralTwo) (q : OrderThirtyTwoQuotient 7)).toAdd :=
    order16Char_zero_index 7 q
  obtain ⟨o, hz, e', _⟩ := marked_root_of_coordinates 7 (1 : G →* CentralTwo) c hc
    (1 : OrderThirtyTwoQuotient 7 →* CentralTwo) hg e (fun _ => rfl) j hj
  exact ⟨⟨o, hz.mp rfl⟩, ⟨e'⟩⟩

/-- At most seven order-thirty-two classes have generator rank at least four. -/
theorem g_thirty_two_rank_ge_four_le_seven :
    gWith (fun G : FiniteGrp.{0} => 4 ≤ Group.rank G) 32 ≤ 7 := by
  let code (j : Order32ElementaryUnmarkedRootIndex) := cls (rootModel ⟨7, j.val⟩)
  have hcover : classesWith (fun G : FiniteGrp.{0} => 4 ≤ Group.rank G) 32 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    obtain ⟨j, ⟨e⟩⟩ := order_thirty_two_high_rank_unmarked_root_cover G hG hr
    exact ⟨j, ((cls_eq_iff G _).2 ⟨e⟩).symm⟩
  calc
    gWith (fun G : FiniteGrp.{0} => 4 ≤ Group.rank G) 32 ≤ (Set.range code).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card Order32ElementaryUnmarkedRootIndex := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 7 := card_order32ElementaryUnmarkedRootIndex

end Erdos1160

/-- info: 'Erdos1160.normal_three_ninety_six_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_ninety_six_classes_le

/-- info: 'Erdos1160.g_thirty_two_le_ninety_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_thirty_two_le_ninety_five

/-- info: 'Erdos1160.g_thirty_two_rank_ge_four_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_thirty_two_rank_ge_four_le_seven

/-- info: 'Erdos1160.order_thirty_two_unmarked_root_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_unmarked_root_cover

/-- info: 'Erdos1160.order_thirty_two_high_rank_unmarked_root_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_high_rank_unmarked_root_cover
