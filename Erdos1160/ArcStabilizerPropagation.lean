module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Subgroup.Finite

/-! # Pointwise stabilizers of overlapping arcs -/

@[expose] public section

namespace Erdos1160.Order25920

/-- In a connected graph, equal stabilizers along one-step shifts propagate
to every endpoint. At each endpoint the backward shift reaches the preceding
neighbor and the forward shifts reach the other neighbors. -/
theorem stabilizer_eq_bot_of_trivial_forward_action
    {G V A : Type*} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]
    (graph : SimpleGraph V) (connected : graph.Preconnected)
    (last previous : A → V) (step : A → A → Prop) (K : A → Subgroup G)
    (hcard : ∀ a b, Nat.card (K a) = Nat.card (K b))
    (hfixed : ∀ a g, g ∈ K a → g • last a = last a)
    (hnext : ∀ a v, graph.Adj (last a) v → v ≠ previous a →
      ∃ b, step a b ∧ last b = v)
    (hprev : ∀ a, ∃ b, step b a ∧ last b = previous a)
    (hshift : ∀ a b, step a b → K a ≤ K b) (a₀ : A) : K a₀ = ⊥ := by
  have heq (a b : A) (h : step a b) : K a = K b :=
    Subgroup.eq_of_le_of_card_ge (hshift a b h) (hcard b a).le
  let W (x : V) := ∃ a, last a = x ∧ K a = K a₀
  have closed {x v : V} (hx : W x) (hv : graph.Adj x v) : W v := by
    obtain ⟨a, rfl, hK⟩ := hx
    by_cases h : v = previous a
    · obtain ⟨b, hb, hlast⟩ := hprev a
      exact ⟨b, hlast.trans h.symm, (heq b a hb).trans hK⟩
    · obtain ⟨b, hb, hlast⟩ := hnext a v hv h
      exact ⟨b, hlast, (heq a b hb).symm.trans hK⟩
  have cover (v : V) : W v := by
    have path := (graph.reachable_iff_reflTransGen (last a₀) v).mp (connected _ _)
    induction path with
    | refl => exact ⟨a₀, rfl, rfl⟩
    | tail _ edge ih => exact closed ih edge
  apply (K a₀).eq_bot_iff_forall.mpr
  intro g hg
  apply eq_of_smul_eq_smul (α := V)
  intro v
  obtain ⟨a, rfl, hK⟩ := cover v
  rw [one_smul]
  exact hfixed a g (hK.symm ▸ hg)

end Erdos1160.Order25920
