module

public import Erdos1160.OrderThirtyTwoMarkedCoordinates
public import Erdos1160.OrderSixteenSymmetricActionCode
public import Erdos1160.TernaryPlaneAutEquiv
public import Erdos1160.SplitActionCount
import all Erdos1160.TernarySylowTwoMatrices

/-!
# Counting order-sixteen complement actions on the ternary plane
-/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

private abbrev Plane := Multiplicative (ZMod 3 × ZMod 3)

private def codes : List Code :=
  (List.finRange 8).flatMap fun a => [(a, false), (a, true)]

private def zeroCode : Code := (0, false)

private def choices (i : Fin 14) (j : ℕ) : List Code :=
  let a := (order16Generators i)[j]?.getD 0
  if orderSixteenCocycleParentMul i a a = 0 then
    codes.filter fun x => codeMul x x == zeroCode
  else codes

private theorem mem_codes (x : Code) : x ∈ codes := by
  obtain ⟨a, b⟩ := x
  refine List.mem_flatMap.mpr ⟨a, List.mem_finRange _, ?_⟩
  cases b <;> simp

private def assignments (i : Fin 14) : (n : ℕ) → List (Fin n → Code)
  | 0 => [Fin.elim0]
  | n + 1 => (choices i n).flatMap fun x =>
    (assignments i n).map fun v => Fin.snoc v x

set_option maxHeartbeats 1000000 in
private theorem mem_assignments (i : Fin 14) (n : ℕ) (v : Fin n → Code)
    (h : ∀ j : Fin n, v j ∈ choices i j.val) : v ∈ assignments i n := by
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := by funext j; exact j.elim0
    simp [assignments, hv]
  | succ n ih =>
    change v ∈ (choices i n).flatMap (fun x => (assignments i n).map (fun w => Fin.snoc w x))
    refine List.mem_flatMap.mpr ⟨v (Fin.last n), h (Fin.last n), ?_⟩
    exact List.mem_map.mpr ⟨Fin.init v, ih _ (fun j => h j.castSucc), Fin.snoc_init_self v⟩

private def eval (i : Fin 14) (v : OrderSixteenActionGeneratorIndex i → Code)
    (a : Fin 16) : Code :=
  ((orderSixteenActionWord i a).map v).foldr codeMul zeroCode

private def edges (i : Fin 14) : List (Fin 16 × ℕ) :=
  ![[(8, 0)], [], [(7, 0), (11, 0), (8, 1)], [(7, 0)], [(13, 1), (7, 0)],
    [(8, 0)], [(7, 0), (12, 1)], [(14, 0), (12, 1), (8, 0), (8, 2), (8, 1), (10, 0)],
    [(5, 1), (3, 2), (7, 0)], [(10, 2), (11, 1), (6, 0)], [(7, 2), (7, 0), (2, 1), (13, 2)],
    [(3, 0), (8, 1)], [(6, 0)], [(6, 0), (3, 0)]] i

private def generatorIndex (i : Fin 14) (j : ℕ) : OrderSixteenActionGeneratorIndex i :=
  ⟨j % (order16Generators i).length, Nat.mod_lt _ (by fin_cases i <;> decide)⟩

private def passes (i : Fin 14) (v : OrderSixteenActionGeneratorIndex i → Code) : Bool :=
  (edges i).all fun edge =>
    let j := generatorIndex i edge.2
    eval i v (orderSixteenCocycleParentMul i edge.1 (orderSixteenActionGenerator i j)) ==
      codeMul (eval i v edge.1) (v j)

private def actionCodes (i : Fin 14) : List (OrderSixteenActionGeneratorIndex i → Code) :=
  (assignments i (order16Generators i).length).filter (passes i)

private theorem codeEquiv_eq_mul (x y : Code) :
    codeEquiv (codeMul x y) = codeEquiv x * codeEquiv y :=
  Subtype.ext (codeUnit_mul x y).symm

private theorem codeEquiv_eq_one : codeEquiv zeroCode = 1 :=
  Subtype.ext (Units.ext coe_code_zero)

private def label (i : Fin 14) (a : Fin 16) : OrderThirtyTwoQuotient i := a

private noncomputable def encode (i : Fin 14) (f : OrderThirtyTwoQuotient i →* ternaryTwoSubgroup) :
    OrderSixteenActionGeneratorIndex i → Code :=
  fun j => codeEquiv.symm (f (label i (orderSixteenActionGenerator i j)))

private theorem eval_encode (i : Fin 14) (f : OrderThirtyTwoQuotient i →* ternaryTwoSubgroup)
    (a : Fin 16) : codeEquiv (eval i (encode i f) a) = f (label i a) := by
  let gen (j : OrderSixteenActionGeneratorIndex i) : OrderThirtyTwoQuotient i :=
    label i (orderSixteenActionGenerator i j)
  have hword (w : List (OrderSixteenActionGeneratorIndex i)) :
      codeEquiv ((w.map (encode i f)).foldr codeMul zeroCode) = f (w.map gen).prod := by
    induction w with
    | nil => rw [List.map_nil, List.map_nil, List.foldr_nil, List.prod_nil, codeEquiv_eq_one, map_one]
    | cons j w ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons, codeEquiv_eq_mul, ih,
        encode, Equiv.apply_symm_apply, map_mul, gen]
  have hg : ((orderSixteenActionWord i a).map gen).prod = label i a :=
    orderSixteenActionEval_generator i a
  unfold eval
  rw [hword, hg]

private theorem encode_injective (i : Fin 14) : Function.Injective (encode i) := by
  intro f g h
  apply MonoidHom.ext
  intro a
  let b : Fin 16 := a
  exact (eval_encode i f b).symm.trans
    ((congrArg (fun v => codeEquiv (eval i v b)) h).trans (eval_encode i g b))

private theorem encode_mem_actionCodes (i : Fin 14)
    (f : OrderThirtyTwoQuotient i →* ternaryTwoSubgroup) : encode i f ∈ actionCodes i := by
  refine List.mem_filter.mpr ⟨mem_assignments i _ _ (fun j => ?_), ?_⟩
  · have hj : (order16Generators i)[j.val]?.getD 0 = orderSixteenActionGenerator i j := by
      simp [orderSixteenActionGenerator]
    unfold choices
    dsimp only
    rw [hj]
    split
    · rename_i h
      refine List.mem_filter.mpr ⟨mem_codes _, beq_iff_eq.mpr ?_⟩
      apply codeEquiv.injective
      rw [codeEquiv_eq_mul, codeEquiv_eq_one]
      unfold encode
      rw [Equiv.apply_symm_apply]
      have hs : label i (orderSixteenActionGenerator i j) * label i (orderSixteenActionGenerator i j) = 1 := h
      exact (f.map_mul _ _).symm.trans ((congrArg f hs).trans f.map_one)
    · exact mem_codes _
  · apply List.all_eq_true.mpr
    intro edge _
    let j := generatorIndex i edge.2
    change (eval i (encode i f) (orderSixteenCocycleParentMul i edge.1 (orderSixteenActionGenerator i j)) ==
      codeMul (eval i (encode i f) edge.1) (encode i f j)) = true
    apply beq_iff_eq.mpr
    apply codeEquiv.injective
    rw [codeEquiv_eq_mul, eval_encode, eval_encode]
    unfold encode
    rw [Equiv.apply_symm_apply]
    exact f.map_mul (label i edge.1) (label i (orderSixteenActionGenerator i j))

/-- The action bounds for the fourteen order-sixteen complement models. -/
def orderSixteenTernaryPlaneBudget : Fin 14 → ℕ :=
  ![48, 16, 144, 40, 72, 56, 64, 496, 136, 120, 168, 52, 36, 36]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem actionCodes_length (i : Fin 14) : (actionCodes i).length ≤ orderSixteenTernaryPlaneBudget i := by
  fin_cases i <;> decide +kernel

private theorem card_hom_to_ternary_sylow (i : Fin 14) :
    Nat.card (OrderThirtyTwoQuotient i →* ternaryTwoSubgroup) ≤ orderSixteenTernaryPlaneBudget i := by
  classical
  let R := (actionCodes i).toFinset
  let f (φ : OrderThirtyTwoQuotient i →* ternaryTwoSubgroup) : R :=
    ⟨encode i φ, List.mem_toFinset.mpr (encode_mem_actionCodes i φ)⟩
  calc
    _ ≤ Nat.card R := Nat.card_le_card_of_injective f
      (fun _ _ h => encode_injective i (congrArg (fun t : R => t.val) h))
    _ = R.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (actionCodes i).length := List.toFinset_card_le _
    _ ≤ _ := actionCodes_length i

private theorem exists_sylow_two_equiv_ternaryTwoSubgroup :
    ∃ S : Sylow 2 (MulAut Plane), Nonempty (S ≃* ternaryTwoSubgroup) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  let S := hp.toSylow (by rw [hindex]; decide)
  let e := ternaryPlaneAutEquiv
  exact ⟨S.mapSurjective (f := e.toMonoidHom) e.surjective,
    ⟨(S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective).symm⟩⟩

/-- The fourteen checked generator-assignment counts bound the numbers of
split groups over their respective complement models. -/
theorem split_plane_order_sixteen_le (i : Fin 14) :
    gWith (HasSplitPresentation (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3)))
      (FiniteGrp.of (OrderThirtyTwoQuotient i))) 144 ≤
      orderSixteenTernaryPlaneBudget i := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := OrderThirtyTwoQuotient i
  obtain ⟨S, ⟨e⟩⟩ := exists_sylow_two_equiv_ternaryTwoSubgroup
  let rep (φ : Q →* ternaryTwoSubgroup) : Q →* MulAut Plane :=
    S.toSubgroup.subtype.comp (e.symm.toMonoidHom.comp φ)
  have hQ : Nat.card Q = 2 ^ 4 := Nat.card_fin 16
  let : Finite (Q →* ternaryTwoSubgroup) := Finite.of_injective
    (fun f : Q →* ternaryTwoSubgroup => (f : Q → ternaryTwoSubgroup)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives (FiniteGrp.of Plane) (FiniteGrp.of Q) 144 (orderSixteenTernaryPlaneBudget i)
  refine ⟨Q →* ternaryTwoSubgroup, inferInstance, rep, card_hom_to_ternary_sylow i, ?_⟩
  intro φ
  obtain ⟨ψ, hψ⟩ := exists_sylow_action_representatives (IsPGroup.of_card hQ) S φ
  refine ⟨e.toMonoidHom.comp ψ, ?_⟩
  have he : rep (e.toMonoidHom.comp ψ) = S.toSubgroup.subtype.comp ψ := by
    apply MonoidHom.ext
    intro x
    change S.toSubgroup.subtype (e.symm (e (ψ x))) = S.toSubgroup.subtype (ψ x)
    rw [e.symm_apply_apply]
  rw [he]
  exact hψ

/-- The ternary-plane action budget totals 1,484. -/
theorem sum_order_sixteen_ternary_plane_budget :
    ∑ i : Fin 14, orderSixteenTernaryPlaneBudget i = 1484 := by
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.split_plane_order_sixteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.split_plane_order_sixteen_le
