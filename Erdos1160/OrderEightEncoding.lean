module

public import Erdos1160.OrderEight
public import Erdos1160.OrderEightCocycleParents

/-!
# Encodings of the five groups of order eight

The tables use the cyclic coordinate, two mixed radix coordinates, three
binary coordinates, or a cyclic coordinate paired with a coset bit.
Decoding the eight labels gives multiplicative bijections to the standard models.
-/

public section

namespace Erdos1160

/-- The carrier of the order-eight quotient table indexed by `i`. -/
@[expose]
def OrderEightParent (_ : Fin 5) : Type := Fin 8

instance (i : Fin 5) : Group (OrderEightParent i) := orderEightParentGroup i

instance (i : Fin 5) : Finite (OrderEightParent i) := inferInstanceAs (Finite (Fin 8))

private local instance (A : Type) [Fintype A] : Fintype (Multiplicative A) :=
  inferInstanceAs (Fintype A)

private def decodeCyclicEight (a : Fin 8) : Multiplicative (ZMod 8) :=
  Multiplicative.ofAdd (a.val : ZMod 8)

private def decodeCyclicFourTimesTwo (a : Fin 8) : Multiplicative (ZMod 4 × ZMod 2) :=
  Multiplicative.ofAdd ((a.val : ZMod 4), ((a.val / 4 : ℕ) : ZMod 2))

private def decodeElementaryEight (a : Fin 8) : Multiplicative (Fin 3 → ZMod 2) :=
  Multiplicative.ofAdd fun i => ((a.val / 2 ^ i.val : ℕ) : ZMod 2)

private def decodeDihedralEight (a : Fin 8) : DihedralGroup 4 :=
  if a.val < 4 then DihedralGroup.r (a.val : ZMod 4) else DihedralGroup.sr (a.val : ZMod 4)

private def decodeQuaternionEight (a : Fin 8) : QuaternionGroup 2 :=
  if a.val < 4 then QuaternionGroup.a (a.val : ZMod 4) else QuaternionGroup.xa (a.val : ZMod 4)

private noncomputable def parentMulEquiv (i : Fin 5) {G : Type} [Group G] (decode : Fin 8 → G)
    (hbij : Function.Bijective decode)
    (hmul : ∀ a b, decode (parentMul i a b) = decode a * decode b) : OrderEightParent i ≃* G :=
  { Equiv.ofBijective decode hbij with map_mul' := hmul }

/-- Index zero encodes the cyclic group of order eight. -/
noncomputable def orderEightParentCyclic : OrderEightParent 0 ≃* Multiplicative (ZMod 8) :=
  parentMulEquiv 0 decodeCyclicEight (by decide +kernel) (by decide +kernel)

/-- Index one encodes the product of the cyclic groups of orders four and two. -/
noncomputable def orderEightParentCyclicProduct : OrderEightParent 1 ≃* Multiplicative (ZMod 4 × ZMod 2) :=
  parentMulEquiv 1 decodeCyclicFourTimesTwo (by decide +kernel) (by decide +kernel)

/-- Index two encodes the elementary abelian group of order eight. -/
noncomputable def orderEightParentElementary : OrderEightParent 2 ≃* Multiplicative (Fin 3 → ZMod 2) :=
  parentMulEquiv 2 decodeElementaryEight (by decide +kernel) (by decide +kernel)

/-- Index three encodes the dihedral group of order eight. -/
noncomputable def orderEightParentDihedral : OrderEightParent 3 ≃* DihedralGroup 4 :=
  parentMulEquiv 3 decodeDihedralEight (by decide +kernel) (by decide +kernel)

/-- Index four encodes the quaternion group of order eight. -/
noncomputable def orderEightParentQuaternion : OrderEightParent 4 ≃* QuaternionGroup 2 :=
  parentMulEquiv 4 decodeQuaternionEight (by decide +kernel) (by decide +kernel)

/-- Every group of order eight is isomorphic to one of the five encoded quotient tables. -/
theorem order_eight_encoded_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 8) :
    ∃ i : Fin 5, Nonempty (G ≃* OrderEightParent i) := by
  rcases order_eight_models G hG with h | h | h | h | h
  · obtain ⟨e⟩ := h
    exact ⟨0, ⟨e.trans orderEightParentCyclic.symm⟩⟩
  · obtain ⟨e⟩ := h
    exact ⟨1, ⟨e.trans orderEightParentCyclicProduct.symm⟩⟩
  · obtain ⟨e⟩ := h
    exact ⟨2, ⟨e.trans orderEightParentElementary.symm⟩⟩
  · obtain ⟨e⟩ := h
    exact ⟨3, ⟨e.trans orderEightParentDihedral.symm⟩⟩
  · obtain ⟨e⟩ := h
    exact ⟨4, ⟨e.trans orderEightParentQuaternion.symm⟩⟩

/-- info: 'Erdos1160.order_eight_encoded_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_eight_encoded_models

end Erdos1160
