module

public import Erdos1160.OrderSixteenSymmetricActionCode
public import Erdos1160.OrderThirtyTwoMarkedCoordinates
import Erdos1160.FrattiniSylowThree
import Erdos1160.OrderThirtyTwoQuotientRank
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lift actions on order-sixteen kernels

The order-sixteen word tables encode each automorphism by its generator
images. The symmetric quotient requires the square of the first action
to be inner. Each non-elementary kernel has rank at most three, so three
conjugacy representatives suffice for the second action.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160


private theorem orderSixteenActionEval_eq_prod (i : Fin 14)
    (values : OrderSixteenActionGeneratorIndex i → OrderThirtyTwoQuotient i) (a : Fin 16) :
    (orderSixteenActionEval i values a : OrderThirtyTwoQuotient i) =
      @List.prod (OrderThirtyTwoQuotient i) _ _ ((orderSixteenActionWord i a).map values) := rfl

private theorem evaluate_automorphism (i : Fin 14) (e : MulAut (OrderThirtyTwoQuotient i))
    (a : Fin 16) : orderSixteenActionEval i (fun k => e (orderSixteenActionGenerator i k)) a = e a := by
  let K := OrderThirtyTwoQuotient i
  let gen (k : OrderSixteenActionGeneratorIndex i) : K := orderSixteenActionGenerator i k
  let w := orderSixteenActionWord i a
  have hv : @List.prod K _ _ (w.map gen) = (a : K) :=
    (orderSixteenActionEval_eq_prod i gen a).symm.trans (orderSixteenActionEval_generator i a)
  have he := (map_list_prod e (w.map gen)).symm
  rw [List.map_map] at he
  exact (orderSixteenActionEval_eq_prod i (fun k => e (gen k)) a).trans (he.trans (congrArg e hv))

/-- A lift action whose square is inner is determined by one of the checked
generator codes for its kernel. -/
theorem card_orderSixteen_inner_square_le (i : Fin 14) (hi : i ≠ 7) :
    Nat.card {e : MulAut (OrderThirtyTwoQuotient i) //
      ∃ u : OrderThirtyTwoQuotient i, e ^ 2 = MulAut.conj u} ≤ orderSixteenInnerSquareActionCap i := by
  let K := OrderThirtyTwoQuotient i
  let A := {e : MulAut K // ∃ u : K, e ^ 2 = MulAut.conj u}
  let B := {v : OrderSixteenActionGeneratorIndex i → Fin 16 // OrderSixteenValidGeneratorCode i v}
  let code (e : A) : B := by
    refine ⟨fun j => e.val (orderSixteenActionGenerator i j), ?_⟩
    unfold OrderSixteenValidGeneratorCode
    simp only [evaluate_automorphism]
    have hone (a : K) : e.val a = 1 ↔ a = 1 := by
      constructor
      · intro ha
        exact e.val.injective (ha.trans e.val.map_one.symm)
      · rintro rfl
        exact e.val.map_one
    refine ⟨fun a ha he => ha ((hone a).mp he), ?_,
      fun a j => e.val.map_mul a (orderSixteenActionGenerator i j), ?_⟩
    · intro j
      let x : K := orderSixteenActionGenerator i j
      change e.val x * e.val x = 1 ↔ x * x = 1
      rw [← e.val.map_mul]
      exact hone _
    obtain ⟨u, hu⟩ := e.property
    refine ⟨u, fun j => ?_⟩
    rw [pow_two] at hu
    exact (evaluate_automorphism i e.val (e.val (orderSixteenActionGenerator i j))).trans
      (DFunLike.congr_fun hu (orderSixteenActionGenerator i j))
  have hinj : Function.Injective code := by
    intro e f h
    apply Subtype.ext
    apply MulEquiv.ext
    intro a
    have hv := congrArg Subtype.val h
    exact (evaluate_automorphism i e.val a).symm.trans ((congrArg (fun v => orderSixteenActionEval i v a) hv).trans
      (evaluate_automorphism i f.val a))
  let D := {v : OrderSixteenPackedActionCode i // OrderSixteenValidPackedCode i v}
  let equiv : B ≃ D := finFunctionFinEquiv.subtypeEquiv (fun v => by
    change OrderSixteenValidGeneratorCode i v ↔ OrderSixteenValidGeneratorCode i (finFunctionFinEquiv.symm (finFunctionFinEquiv v))
    rw [Equiv.symm_apply_apply])
  exact (Nat.card_le_card_of_injective code hinj).trans
    ((Nat.card_congr equiv).trans_le ((Nat.card_eq_fintype_card (α := D)).trans_le (orderSixteen_generator_code_cap i hi)))

/-- The center orders of the order-sixteen quotient tables. -/
def orderSixteenCenterCap : Fin 14 → ℕ :=
  ![16, 16, 16, 4, 4, 4, 16, 16, 4, 4, 4, 2, 2, 2]

private def commutesWithAll (i : Fin 14) (x : Fin 16) : Prop :=
  ∀ y : Fin 16, orderSixteenCocycleParentMul i y x = orderSixteenCocycleParentMul i x y

private instance (i : Fin 14) (x : Fin 16) : Decidable (commutesWithAll i x) := by
  unfold commutesWithAll
  infer_instance

/-- The center cardinality is read directly from the multiplication table. -/
theorem card_orderSixteen_center_le (i : Fin 14) :
    Nat.card (Subgroup.center (OrderThirtyTwoQuotient i)) ≤ orderSixteenCenterCap i := by
  let code (x : Subgroup.center (OrderThirtyTwoQuotient i)) :
      {x : Fin 16 // commutesWithAll i x} := ⟨x.val, Subgroup.mem_center_iff.mp x.property⟩
  refine (Nat.card_le_card_of_injective code ?_).trans ?_
  · intro x y h
    exact Subtype.ext (congrArg (fun z : {x : Fin 16 // commutesWithAll i x} => z.val) h)
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

/-- The non-elementary order-sixteen kernels have no Sylow three-subgroup
of order nine in their automorphism groups. -/
theorem nine_not_dvd_card_mulAut_orderSixteen_nonElementary (i : Fin 14) (hi : i ≠ 7) :
    ¬ 9 ∣ Nat.card (MulAut (OrderThirtyTwoQuotient i)) := by
  intro h9
  let K := OrderThirtyTwoQuotient i
  let gen (k : OrderSixteenActionGeneratorIndex i) : K := orderSixteenActionGenerator i k
  have hword : ∀ a : K, @List.prod K _ _ ((orderSixteenActionWord i a).map gen) = a := by
    intro a
    exact (orderSixteenActionEval_eq_prod i gen a).symm.trans (orderSixteenActionEval_generator i a)
  have hlen : (order16Generators i).length ≤ 3 := by
    fin_cases i <;> first | exact (hi rfl).elim | decide
  have hr : Group.rank K ≤ 3 :=
    (group_rank_le_of_generator_words (Q := K) _ gen
      (orderSixteenActionWord i) hword).trans hlen
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut K) := Finite.of_injective (fun e : MulAut K => (e : K → K))
    DFunLike.coe_injective
  let S : Sylow 3 (MulAut K) := Classical.choice inferInstance
  have hcard : Nat.card K = 2 ^ 4 := by
    change Nat.card (Fin 16) = 2 ^ 4
    rw [Nat.card_fin]
    decide
  have hdiv := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hcard) S
  have hfac : (Group.rank K / 2).factorial.factorization 3 = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by omega)
  have hsmall := Nat.le_of_dvd (by positivity) hdiv
  rw [hfac, add_zero] at hsmall
  have hpow : 3 ^ (Group.rank K / 2) ≤ 3 := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (show Group.rank K / 2 ≤ 1 by omega)).trans_eq
      (by decide)
  have hlarge := Nat.le_of_dvd Nat.card_pos (S.pow_dvd_card_of_pow_dvd_card (n := 2) h9)
  omega

/-- The summed lift counts over the thirteen non-elementary kernel tables. -/
theorem orderSixteen_nonElementary_action_budget :
    (∑ i : {i : Fin 14 // i ≠ 7},
      orderSixteenInnerSquareActionCap i.val * 3 * orderSixteenCenterCap i.val ^ 2) ≤ 79296 := by
  decide +kernel

/-- info: 'Erdos1160.card_orderSixteen_inner_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_orderSixteen_inner_square_le

/-- info: 'Erdos1160.nine_not_dvd_card_mulAut_orderSixteen_nonElementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_not_dvd_card_mulAut_orderSixteen_nonElementary

end Erdos1160
