module

public import Erdos1160.Order1440GraphBlocks

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The local action and the distance-two layer

Transitivity on ordered pairs of distinct neighbors gives transitivity on
the distance-two layer. A fixed-point-free action of order dividing three on
that layer makes its cardinality divisible by three.
-/

@[expose] public section

namespace Erdos1160

variable {V H : Type*} [Finite V] [Group H] [MulAction H V] (Γ : SimpleGraph V)

/-- A vertex stabilizer is transitive on ordered pairs of distinct neighbors. -/
def GraphLocalTwoTransitive : Prop :=
  ∀ x : V, ∀ a b c d : Γ.neighborSet x, a ≠ b → c ≠ d →
    ∃ g : H, g • x = x ∧ g • a.val = c.val ∧ g • b.val = d.val

/-- Local two-transitivity makes a vertex stabilizer transitive on vertices
at distance two. -/
theorem graph_distance_two_transitive_of_local_two_transitive
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (hdeg : ∀ x : V, 1 < Nat.card (Γ.neighborSet x))
    (hlocal : GraphLocalTwoTransitive (H := H) Γ)
    {x y y' : V} (hy : GraphDistanceTwo Γ x y) (hy' : GraphDistanceTwo Γ x y') :
    ∃ g : H, g • x = x ∧ g • y = y' := by
  obtain ⟨a, hxa, hya⟩ := hy.2.2
  obtain ⟨b, hxb, hyb⟩ := hy'.2.2
  let : Nontrivial (Γ.neighborSet x) := Finite.one_lt_card_iff_nontrivial.mp (hdeg x)
  let A : Γ.neighborSet x := ⟨a, hxa⟩
  let B : Γ.neighborSet x := ⟨b, hxb⟩
  obtain ⟨a', ha'⟩ := exists_ne A
  obtain ⟨b', hb'⟩ := exists_ne B
  obtain ⟨g, hgx, hga, _⟩ := hlocal x A a' B b' ha'.symm hb'.symm
  have hba : Γ.Adj b (g • y) := by
    rw [← show g • a = b from hga, hact]
    exact hya.symm
  let X : Γ.neighborSet b := ⟨x, hxb.symm⟩
  let Y : Γ.neighborSet b := ⟨g • y, hba⟩
  let Y' : Γ.neighborSet b := ⟨y', hyb.symm⟩
  have hXY : X ≠ Y := by
    intro h
    apply hy.1
    apply (MulAction.toPerm g).injective
    exact hgx.trans (congrArg Subtype.val h)
  have hXY' : X ≠ Y' := fun h => hy'.1 (congrArg Subtype.val h)
  obtain ⟨k, _, hkx, hky⟩ := hlocal b X Y X Y' hXY hXY'
  refine ⟨k * g, ?_, ?_⟩
  · rw [mul_smul, hgx]
    exact hkx
  · rw [mul_smul]
    exact hky

/-- The distance-two layer has cardinality divisible by three if an element
of order dividing three fixes exactly the base vertex and its neighbors. -/
theorem three_dvd_card_graph_distance_two
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (x : V) (g : H) (hg : g ^ 3 = 1)
    (hfix : ∀ y : V, g • y = y ↔ y = x ∨ Γ.Adj x y) :
    3 ∣ Nat.card {y // GraphDistanceTwo Γ x y} := by
  classical
  let T := {y // GraphDistanceTwo Γ x y}
  let : Fintype T := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx : g • x = x := (hfix x).mpr (Or.inl rfl)
  let s : Equiv.Perm T := (MulAction.toPerm g).subtypeEquiv fun y => by
    change GraphDistanceTwo Γ x y ↔ GraphDistanceTwo Γ x (g • y)
    simpa only [hx] using (graphDistanceTwo_smul_iff Γ hact g x y).symm
  have hpow : s ^ 3 = 1 := by
    ext y
    change g • g • g • y.val = y.val
    rw [← mul_smul, ← mul_smul, mul_assoc, ← pow_three, hg, one_smul]
  have hsupp : s.support = Finset.univ := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    have hy : g • y.val = y.val := congrArg Subtype.val h
    rcases (hfix y.val).mp hy with he | ha
    · exact y.property.1 he.symm
    · exact y.property.2.1 ha
  have hm := Equiv.Perm.card_compl_support_modEq (p := 3) (n := 1) (σ := s) (by
    simpa only [pow_one] using hpow)
  rw [hsupp, Finset.compl_univ, Finset.card_empty] at hm
  rw [show Nat.card T = Fintype.card T from Nat.card_eq_fintype_card]
  exact Nat.modEq_zero_iff_dvd.mp hm.symm

end Erdos1160
