module

public import Erdos1160.CentralTwoCocycleTransport
public import Erdos1160.Classes
public import Erdos1160.ForwardOrbitForest

/-!
# Forward orbit covers for binary central extensions

The state only needs to define a group when a normalized factor set
realizes it. An orbit edge transports this factor set and preserves its
isomorphism class.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The finite group obtained from a binary factor set. -/
def centralTwoModel {Q : Type} [Group Q] [Finite Q] (f : Q → Q → ZMod 2)
    (hf : IsCentralTwoCocycle f) : FiniteGrp.{0} :=
  @FiniteGrp.of (Q × ZMod 2) (centralTwoGroup f hf) inferInstance

/-- Transport along a quotient automorphism preserves the group class. -/
theorem centralTwoModel_class_eq_of_transport {Q : Type} [Group Q] [Finite Q]
    {f g : Q → Q → ZMod 2} (hf : IsCentralTwoCocycle f) (hg : IsCentralTwoCocycle g)
    {a : Q ≃* Q} {u : Q → ZMod 2} (h : CentralTwoTransport a f g u) :
    cls (centralTwoModel f hf) = cls (centralTwoModel g hg) :=
  (cls_eq_iff _ _).2 ⟨centralTwo_mulEquiv_of_transport a hf hg h⟩

/-- The number of realized binary extension classes is bounded by the root
list of a checked forward orbit forest. -/
theorem centralTwo_classes_ncard_le_forward_roots {Q : Type} [Group Q] [Finite Q]
    (F : PackedOrbitForest) (S : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})))
    (roots : List ℕ) (root : ℕ → Bool) (step : ℕ → ℕ → ℕ)
    (realizes : Fin F.stateCount → (Q → Q → ZMod 2) → Prop)
    (hmove : ∀ (g : ℕ) (x y : Fin F.stateCount), g < F.generatorCount → step g x.val = y.val →
      ∀ f, IsCentralTwoCocycle f → realizes x f →
        ∃ f', IsCentralTwoCocycle f' ∧ realizes y f' ∧
          ∃ (a : Q ≃* Q) (u : Q → ZMod 2), CentralTwoTransport a f' f u)
    (hblock : 0 < F.blockSize)
    (hchecks : ∀ block : Fin F.blockCount, F.forwardBlockCheck root step block.val = true)
    (hroot : ∀ {x : Fin F.stateCount} {f} (hf : IsCentralTwoCocycle f),
      root x.val = true → realizes x f → cls (centralTwoModel f hf) ∈ S → x.val ∈ roots)
    (hunique : ∀ {x f g}, IsCentralTwoCocycle f → IsCentralTwoCocycle g →
      realizes x f → realizes x g → f = g)
    (hcover : ∀ c ∈ S, ∃ (x : Fin F.stateCount) (f : Q → Q → ZMod 2) (hf : IsCentralTwoCocycle f),
      realizes x f ∧ cls (centralTwoModel f hf) = c) : S.ncard ≤ roots.length := by
  let covers (x : Fin F.stateCount) (c : Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    c ∈ S ∧ ∃ (f : Q → Q → ZMod 2) (hf : IsCentralTwoCocycle f), realizes x f ∧ cls (centralTwoModel f hf) = c
  refine F.ncard_le_length_of_forward_cover S roots root step covers ?_ hblock hchecks ?_ ?_ ?_
  · intro g x y hg hxy c
    rintro ⟨hS, f, hf, hx, rfl⟩
    obtain ⟨f', hf', hy, a, u, h⟩ := hmove g x y hg hxy f hf hx
    exact ⟨hS, f', hf', hy, centralTwoModel_class_eq_of_transport hf' hf h⟩
  · intro x c hx
    rintro ⟨hS, f, hf, hreal, rfl⟩
    exact hroot hf hx hreal hS
  · intro x c d
    rintro ⟨_, f, hf, hxf, rfl⟩ ⟨_, g, hg, hxg, rfl⟩
    cases hunique hf hg hxf hxg
    rfl
  · intro c hc
    obtain ⟨x, f, hf, hx, hclass⟩ := hcover c hc
    exact ⟨x, hc, f, hf, hx, hclass⟩

end Erdos1160

/-- info: 'Erdos1160.centralTwo_classes_ncard_le_forward_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralTwo_classes_ncard_le_forward_roots
