module

public import Erdos1160.OrderEightEncoding
import Erdos1160.TernaryOrderEightCertificate
import Mathlib.Tactic.FinCases

/-!
# Onto quaternary characters of order-eight groups

Only the cyclic and mixed abelian tables admit a character attaining an
odd value. In each case, a change of generators turns that character into
reduction of the first coordinate modulo four.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The two order-eight tables admitting an onto character to the cyclic group of order four. -/
def orderEightQuaternaryGroupId (j : Fin 2) : Fin 5 := ![0, 1] j

private def firstCoordinate (x : Fin 8) : ZMod 4 := (x.val : ZMod 4)

/-- The quaternary character on the associated order-eight table. -/
def orderEightQuaternaryCharacter (j : Fin 2) :
    OrderEightParent (orderEightQuaternaryGroupId j) →* Multiplicative (ZMod 4) where
  toFun x := Multiplicative.ofAdd (x.val : ZMod 4)
  map_one' := rfl
  map_mul' x y := by
    have h : ∀ (k : Fin 2) (a b : Fin 8),
        ((parentMul (orderEightQuaternaryGroupId k) a b).val : ZMod 4) =
          (a.val : ZMod 4) + (b.val : ZMod 4) := by
      decide +kernel
    exact congrArg Multiplicative.ofAdd (h j x y)

private def relabel (j : Fin 2) (q : Fin 4) (x : Fin 8) : Fin 8 :=
  let u := if q.val % 2 = 0 then 1 else 3
  let v := if q.val < 2 then 0 else 2
  if j = 0 then Fin.ofNat 8 (u * x.val)
  else Fin.ofNat 8 ((u * (x.val % 4) + v * (x.val / 4)) % 4 + 4 * (x.val / 4))

private theorem relabel_involutive : ∀ (j : Fin 2) (q : Fin 4) (x : Fin 8),
    relabel j q (relabel j q x) = x := by
  decide +kernel

private theorem relabel_mul : ∀ (j : Fin 2) (q : Fin 4) (x y : Fin 8),
    relabel j q (parentMul (orderEightQuaternaryGroupId j) x y) =
      parentMul (orderEightQuaternaryGroupId j) (relabel j q x) (relabel j q y) := by
  decide +kernel

private def relabelMulEquiv (j : Fin 2) (q : Fin 4) :
    OrderEightParent (orderEightQuaternaryGroupId j) ≃*
      OrderEightParent (orderEightQuaternaryGroupId j) where
  toFun := relabel j q
  invFun := relabel j q
  left_inv := relabel_involutive j q
  right_inv := relabel_involutive j q
  map_mul' := relabel_mul j q

private def evalGenerators (i : Fin 5) (a b c : ZMod 4) (x : Fin 8) : ZMod 4 :=
  (orderEightExp i x 2 : ZMod 4) * c +
    ((orderEightExp i x 1 : ZMod 4) * b + (orderEightExp i x 0 : ZMod 4) * a)

-- The square relations constrain the generator values. In the dihedral
-- and quaternion tables, the two orders of multiplication also detect inversion.
private def relationPairs (i : Fin 5) : Fin 3 → Fin 8 × Fin 8 :=
  ![![(0, 0), (0, 0), (0, 0)], ![(4, 4), (0, 0), (0, 0)],
    ![(1, 1), (2, 2), (4, 4)], ![(1, 4), (4, 1), (4, 4)],
    ![(1, 4), (4, 1), (4, 4)]] i

private def respectsRelations (i : Fin 5) (f : Fin 8 → ZMod 4) : Prop :=
  ∀ k : Fin 3, f (parentMul i (relationPairs i k).1 (relationPairs i k).2) =
    f (relationPairs i k).1 + f (relationPairs i k).2

private instance (i : Fin 5) (f : Fin 8 → ZMod 4) : Decidable (respectsRelations i f) :=
  inferInstanceAs (Decidable (∀ k : Fin 3, f (parentMul i (relationPairs i k).1
    (relationPairs i k).2) = f (relationPairs i k).1 + f (relationPairs i k).2))

private def attainsOdd (f : Fin 8 → ZMod 4) : Prop := ∃ x, f x = 1 ∨ f x = 3

private instance (f : Fin 8 → ZMod 4) : Decidable (attainsOdd f) :=
  inferInstanceAs (Decidable (∃ x, f x = 1 ∨ f x = 3))

private def matchesModel (i : Fin 5) (f : Fin 8 → ZMod 4) : Prop :=
  ∃ (j : Fin 2) (q : Fin 4), orderEightQuaternaryGroupId j = i ∧
    ∀ x, firstCoordinate (relabel j q x) = f x

private instance (i : Fin 5) (f : Fin 8 → ZMod 4) : Decidable (matchesModel i f) :=
  inferInstanceAs (Decidable (∃ (j : Fin 2) (q : Fin 4), orderEightQuaternaryGroupId j = i ∧
    ∀ x, firstCoordinate (relabel j q x) = f x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem model_check (i : Fin 5) : ∀ a b c : ZMod 4,
    respectsRelations i (evalGenerators i a b c) → attainsOdd (evalGenerators i a b c) →
      matchesModel i (evalGenerators i a b c) := by
  fin_cases i <;> decide +kernel

/-- Two marked models cover all quaternary characters attaining an odd value on an order-eight group. -/
theorem order_eight_onto_quaternary_marked_cover (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 8) (χ : H →* Multiplicative (ZMod 4))
    (hχ : ∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3) :
    ∃ j : Fin 2, ∃ e : H ≃* OrderEightParent (orderEightQuaternaryGroupId j),
      ∀ x, orderEightQuaternaryCharacter j (e x) = χ x := by
  obtain ⟨i, ⟨e⟩⟩ := order_eight_encoded_models H hH
  let χ' := χ.comp e.symm.toMonoidHom
  let f (x : Fin 8) := (χ' (x : OrderEightParent i)).toAdd
  have hf : f = evalGenerators i (f (orderEightGen i 0)) (f (orderEightGen i 1))
      (f (orderEightGen i 2)) := by
    funext x
    have hx := congrArg (fun t : OrderEightParent i => (χ' t).toAdd) (orderEight_gen_factorization i x)
    simpa only [f, evalGenerators, map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul] using hx
  have hRelations : respectsRelations i f := fun k =>
    congrArg Multiplicative.toAdd (χ'.map_mul ((relationPairs i k).1 : OrderEightParent i)
      (relationPairs i k).2)
  have hOdd : attainsOdd f := by
    obtain ⟨x, hx⟩ := hχ
    refine ⟨e x, ?_⟩
    change (χ (e.symm (e x))).toAdd = 1 ∨ (χ (e.symm (e x))).toAdd = 3
    rwa [e.symm_apply_apply]
  have hModel : matchesModel i f := by
    have h := model_check i (f (orderEightGen i 0)) (f (orderEightGen i 1)) (f (orderEightGen i 2))
    rw [← hf] at h
    exact h hRelations hOdd
  obtain ⟨j, q, hj, h⟩ := hModel
  subst i
  refine ⟨j, e.trans (relabelMulEquiv j q), fun x => ?_⟩
  exact (congrArg Multiplicative.ofAdd (h (e x : Fin 8))).trans
    (congrArg χ (e.symm_apply_apply x))

end Erdos1160

/-- info: 'Erdos1160.order_eight_onto_quaternary_marked_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_eight_onto_quaternary_marked_cover
