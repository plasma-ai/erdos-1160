module

public import Erdos1160.OrderThirtyTwoMarkedCoordinates
public import Erdos1160.OrderSixteenCocycleLaws
public import Erdos1160.OrderSixteenCocycleLinear
public import Erdos1160.OrderSixteenBinaryCharacters
public import Erdos1160.OrderSixteenCocycleAutomorphisms
public import Erdos1160.OrderThirtyTwoMarkedOrbits
public import Erdos1160.CentralTwoCocycleTransport
import Erdos1160.BinaryAssignment
import Mathlib.Tactic.FinCases

/-!
# Groups and characters represented by the orbit certificate

The checked column equations extend by binary addition. Each certified
step therefore gives an isomorphism of order-thirty-two extensions
which preserves the character. Following the steps gives a group and
character indexed by a root.
-/

@[expose] public section

namespace Erdos1160

def order32Cocycle (i : Fin 14) (k : ℕ) :
    OrderThirtyTwoQuotient i → OrderThirtyTwoQuotient i → ZMod 2 :=
  orderSixteenCocycleBit (orderSixteenCocycleCode i k)

theorem order32Cocycle_valid (i : Fin 14) (k : ℕ) : IsCentralTwoCocycle (order32Cocycle i k) := by
  obtain ⟨h, h0l, h0r, _⟩ := order_sixteen_cocycle_code_laws i k
  exact ⟨h, h0l, h0r⟩

private def modelAut (i : Fin 14) (g : Fin (order16AutCount i)) :
    OrderThirtyTwoQuotient i ≃* OrderThirtyTwoQuotient i :=
  { order16AutEquiv i g with map_mul' := order16Aut_mul i g }

private def imageAssignment (i : Fin 14) (g k : ℕ) : ℕ :=
  binaryAssignment (orderSixteenCocycleRank i) (order16AutCocycleImage i g) k

private def modelCochain (i : Fin 14) (g k : ℕ) (x : OrderThirtyTwoQuotient i) : ZMod 2 :=
  BinaryPivot.bit (binaryAssignment (orderSixteenCocycleRank i)
    (fun col => (((order16AutoAt i g).sourceCochains)[col]?).getD 0) k) x

private theorem order32Cocycle_xor (i : Fin 14) (a b : ℕ) :
    order32Cocycle i (a ^^^ b) = order32Cocycle i a + order32Cocycle i b := by
  funext x y
  change orderSixteenCocycleBit (orderSixteenCocycleCode i (a ^^^ b)) x y =
    orderSixteenCocycleBit (orderSixteenCocycleCode i a) x y +
      orderSixteenCocycleBit (orderSixteenCocycleCode i b) x y
  rw [orderSixteenCocycleCode_xor]
  exact BinaryPivot.bit_xor _ _ (orderSixteenCocycleColumn x y)

private theorem modelCochain_xor (i : Fin 14) (g a b : ℕ) :
    modelCochain i g (a ^^^ b) = modelCochain i g a + modelCochain i g b := by
  funext x
  simp only [modelCochain, binaryAssignment_xor, Pi.add_apply]
  exact BinaryPivot.bit_xor _ _ (x : Fin 16)

private theorem order32Cocycle_zero (i : Fin 14) : order32Cocycle i 0 = 0 := by
  funext x y
  simp [order32Cocycle, orderSixteenCocycleCode_zero, orderSixteenCocycleBit, BinaryPivot.bit]

private theorem modelCochain_zero (i : Fin 14) (g : ℕ) : modelCochain i g 0 = 0 := by
  funext x
  simp [modelCochain, BinaryPivot.bit]

private theorem modelAut_transport (i : Fin 14) (g : Fin (order16AutCount i)) (k : ℕ)
    (hk : k < 2 ^ orderSixteenCocycleRank i) :
    CentralTwoTransport (modelAut i g) (order32Cocycle i k)
      (order32Cocycle i (imageAssignment i g.val k)) (modelCochain i g.val k) := by
  let P (v : ℕ) := CentralTwoTransport (modelAut i g) (order32Cocycle i v)
    (order32Cocycle i (imageAssignment i g.val v)) (modelCochain i g.val v)
  refine binaryAssignment_induction (P := P) (orderSixteenCocycleRank i) ?_ ?_ ?_ k hk
  · simpa only [P, imageAssignment, binaryAssignment_zero, order32Cocycle_zero, modelCochain_zero]
      using CentralTwoTransport.zero (modelAut i g)
  · intro a b ha hb
    simpa only [P, imageAssignment, binaryAssignment_xor, order32Cocycle_xor, modelCochain_xor]
      using CentralTwoTransport.add ha hb
  · intro j hj
    have h := order16Aut_basis_transport i g ⟨j, hj⟩
    intro a b
    change order32Cocycle i (2 ^ j) a b + modelCochain i g.val (2 ^ j) (a * b) =
      modelCochain i g.val (2 ^ j) a + modelCochain i g.val (2 ^ j) b +
      order32Cocycle i (imageAssignment i g.val (2 ^ j)) (modelAut i g a) (modelAut i g b)
    have hp := orderSixteenCocycleCode_two_pow i ⟨j, hj⟩
    have hu (x : OrderThirtyTwoQuotient i) : modelCochain i g.val (2 ^ j) x =
        order16AutCochain i g.val j x := by
      rw [modelCochain, binaryAssignment_two_pow _ _ hj]
      rfl
    have ha (x : OrderThirtyTwoQuotient i) :
        (modelAut i g x : Fin 16) = order16AutPerm i g.val x := rfl
    simp only [order32Cocycle, hu, ha, imageAssignment, binaryAssignment_two_pow _ _ hj, hp]
    exact h a b

/-- The group for a packed cocycle assignment and quotient table. -/
def OrderThirtyTwoModel (i : Fin 14) (_ : ℕ) : Type := OrderThirtyTwoQuotient i × ZMod 2

instance (i : Fin 14) (k : ℕ) : Group (OrderThirtyTwoModel i k) :=
  centralTwoGroup (order32Cocycle i k) (order32Cocycle_valid i k)

instance (i : Fin 14) (k : ℕ) : Finite (OrderThirtyTwoModel i k) :=
  inferInstanceAs (Finite (Fin 16 × ZMod 2))

/-- The marked states of a quotient, including every cocycle assignment and character. -/
abbrev OrderThirtyTwoState (i : Fin 14) := Fin (order32PackedOrbitForest i).stateCount

/-- The cocycle assignment of a marked state. -/
def order32StateAssignment {i : Fin 14} (s : OrderThirtyTwoState i) : ℕ :=
  s.val / order16CharCount i

/-- The character index of a marked state. -/
def order32StateCharIndex {i : Fin 14} (s : OrderThirtyTwoState i) : ℕ :=
  s.val % order16CharCount i

theorem order32OrbitCocycleRank_eq (i : Fin 14) :
    order32OrbitCocycleRank i = orderSixteenCocycleRank i := by
  fin_cases i <;> decide +kernel

private theorem stateAssignment_lt {i : Fin 14} (s : OrderThirtyTwoState i) :
    order32StateAssignment s < 2 ^ orderSixteenCocycleRank i := by
  apply (Nat.div_lt_iff_lt_mul (order16CharCount_pos i)).2
  simpa only [order32PackedOrbitForest_stateCount, order32OrbitCocycleRank_eq] using s.isLt

/-- The group belonging to a marked state. -/
abbrev OrderThirtyTwoStateModel {i : Fin 14} (s : OrderThirtyTwoState i) :=
  OrderThirtyTwoModel i (order32StateAssignment s)

/-- A state's marked character is the listed character of its quotient, composed with projection. -/
def order32StateCharacter {i : Fin 14} (s : OrderThirtyTwoState i) :
    OrderThirtyTwoStateModel s →* CentralTwo := by
  let j : Fin (order16CharCount i) :=
    ⟨order32StateCharIndex s, Nat.mod_lt _ (order16CharCount_pos i)⟩
  exact
    { toFun := fun x => Multiplicative.ofAdd (order16Char i j.val x.1)
      map_one' := congrArg Multiplicative.ofAdd (order16Char_at_identity i j)
      map_mul' x y := congrArg Multiplicative.ofAdd (order16Char_mul i j x.1 y.1) }

private def StateEquivalent (i : Fin 14) (s t : OrderThirtyTwoState i) : Prop :=
  (order32StateCharIndex s = 0 ↔ order32StateCharIndex t = 0) ∧
  ∃ e : OrderThirtyTwoStateModel s ≃* OrderThirtyTwoStateModel t,
    ∀ x, order32StateCharacter t (e x) = order32StateCharacter s x

private theorem stateEquivalent_refl (i : Fin 14) (s : OrderThirtyTwoState i) : StateEquivalent i s s :=
  ⟨Iff.rfl, MulEquiv.refl _, fun _ => rfl⟩

private theorem stateEquivalent_trans (i : Fin 14) {s t u : OrderThirtyTwoState i}
    (hst : StateEquivalent i s t) (htu : StateEquivalent i t u) : StateEquivalent i s u := by
  obtain ⟨h, e, he⟩ := hst
  obtain ⟨h', e', he'⟩ := htu
  exact ⟨h.trans h', e.trans e', fun x => (he' (e x)).trans (he x)⟩

private theorem stateEquivalent_of_step (i : Fin 14) (g : ℕ) (x y : OrderThirtyTwoState i)
    (hg : g < order16AutCount i) (hstep : order32MarkedStep i g y.val = x.val) :
    StateEquivalent i x y := by
  let c := order16CharCount i
  let h : Fin c := ⟨order32StateCharIndex y, Nat.mod_lt _ (order16CharCount_pos i)⟩
  have hchar := order16AutCharImage_lt i ⟨g, hg⟩ h
  have hstep' :
      imageAssignment i g (order32StateAssignment y) * c +
        order16AutCharImage i g h.val = x.val := by
    unfold order32MarkedStep at hstep
    rw [order32OrbitCocycleRank_eq] at hstep
    exact hstep
  have hdiv : order32StateAssignment x = imageAssignment i g (order32StateAssignment y) := by
    rw [order32StateAssignment, ← hstep', Nat.mul_comm _ c, Nat.mul_add_div (order16CharCount_pos i),
      Nat.div_eq_of_lt hchar, add_zero]
  have hmod : order32StateCharIndex x = order16AutCharImage i g h.val := by
    rw [order32StateCharIndex, ← hstep', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hchar]
  have hpair : ∃ e : OrderThirtyTwoStateModel y ≃* OrderThirtyTwoStateModel x,
      ∀ z, (e z).1 = order16AutPerm i g z.1 := by
    change ∃ e : OrderThirtyTwoModel i (order32StateAssignment y) ≃*
        OrderThirtyTwoModel i (order32StateAssignment x), ∀ z, (e z).1 = order16AutPerm i g z.1
    rw [hdiv]
    exact ⟨centralTwo_mulEquiv_of_transport (modelAut i ⟨g, hg⟩)
      (order32Cocycle_valid i (order32StateAssignment y))
      (order32Cocycle_valid i (imageAssignment i g (order32StateAssignment y)))
      (modelAut_transport i ⟨g, hg⟩ _ (stateAssignment_lt y)), fun _ => rfl⟩
  obtain ⟨e, he⟩ := hpair
  have hm (z : OrderThirtyTwoStateModel y) : order32StateCharacter x (e z) = order32StateCharacter y z := by
    apply Multiplicative.toAdd.injective
    change order16Char i (order32StateCharIndex x) (e z).1 =
      order16Char i (order32StateCharIndex y) z.1
    rw [hmod, he]
    exact order16Aut_char i ⟨g, hg⟩ h z.1
  refine ⟨?_, e.symm, fun z => ?_⟩
  · simpa only [order32StateCharIndex, hstep] using order32MarkedStep_unmarked_iff i g y.val hg
  · simpa only [e.apply_symm_apply] using (hm (e.symm z)).symm

/-- Every marked state is isomorphic to a root state, with its mark preserved. -/
theorem order32_state_model_root (i : Fin 14) (s : OrderThirtyTwoState i) :
    ∃ o : Fin (order32MarkedRootList i).length,
      let r := order32OrbitRepresentative i o
      (order32StateCharIndex s = 0 ↔ order32StateCharIndex r = 0) ∧
      ∃ e : OrderThirtyTwoStateModel s ≃* OrderThirtyTwoStateModel r,
        ∀ x, order32StateCharacter r (e x) = order32StateCharacter s x := by
  refine order32OrbitRoot i (stateEquivalent_refl i) ?_ (stateEquivalent_of_step i) s
  intro x y z hxy hyz
  exact stateEquivalent_trans i hxy hyz

end Erdos1160
