module

public import Erdos1160.CentralTwoForwardCover
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Indexed covers of binary central extensions

Groups may be covered by any chart. Their class count is bounded by the
sum of the root counts, even where the chart covers overlap.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem ncard_le_sum_of_cover {I A : Type*} [Fintype I]
    (S : Set A) (C : I → Set A) (hfinite : ∀ i, (C i).Finite)
    (hcover : ∀ a ∈ S, ∃ i, a ∈ C i) : S.ncard ≤ ∑ i, (C i).ncard := by
  classical
  let (i : I) : Finite (C i) := (hfinite i).to_subtype
  let index (a : S) := (hcover a.val a.property).choose
  let f (a : S) : Σ i, C i := ⟨index a, ⟨a.val, (hcover a.val a.property).choose_spec⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : Σ i, C i => x.2.val) hab)
  have hcard := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq, Nat.card_sigma] using hcard

/-- A finite collection of checked charts bounds the class count by the sum
of its nonsplit root counts. Only realized states participate in the cover. -/
theorem centralTwo_classes_ncard_le_indexed_forward_roots {I : Type*} [Fintype I]
    (Q : I → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (F : I → PackedOrbitForest) (S : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0}))) (hS : S.Finite)
    (roots : I → List ℕ) (root : I → ℕ → Bool) (step : I → ℕ → ℕ → ℕ)
    (realizes : ∀ i, Fin (F i).stateCount → (Q i → Q i → ZMod 2) → Prop)
    (hmove : ∀ i (g : ℕ) (x y : Fin (F i).stateCount),
      g < (F i).generatorCount → step i g x.val = y.val →
      ∀ f, IsCentralTwoCocycle f → realizes i x f →
        ∃ f', IsCentralTwoCocycle f' ∧ realizes i y f' ∧
          ∃ (a : Q i ≃* Q i) (u : Q i → ZMod 2), CentralTwoTransport a f' f u)
    (hblock : ∀ i, 0 < (F i).blockSize)
    (hchecks : ∀ i (block : Fin (F i).blockCount), (F i).forwardBlockCheck (root i) (step i) block.val = true)
    (hroot : ∀ i {x : Fin (F i).stateCount} {f} (hf : IsCentralTwoCocycle f),
      root i x.val = true → realizes i x f → cls (centralTwoModel f hf) ∈ S → x.val ∈ roots i)
    (hunique : ∀ i {x f g}, IsCentralTwoCocycle f → IsCentralTwoCocycle g →
      realizes i x f → realizes i x g → f = g)
    (hcover : ∀ c ∈ S, ∃ (i : I) (x : Fin (F i).stateCount) (f : Q i → Q i → ZMod 2)
      (hf : IsCentralTwoCocycle f), realizes i x f ∧ cls (centralTwoModel f hf) = c) :
    S.ncard ≤ ∑ i, (roots i).length := by
  let C (i : I) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    {c | c ∈ S ∧ ∃ (x : Fin (F i).stateCount) (f : Q i → Q i → ZMod 2)
      (hf : IsCentralTwoCocycle f), realizes i x f ∧ cls (centralTwoModel f hf) = c}
  have hsum : S.ncard ≤ ∑ i, (C i).ncard := by
    refine ncard_le_sum_of_cover S C (fun i => hS.subset fun _ h => ?_) ?_
    · exact h.1
    · intro c hc
      obtain ⟨i, x, f, hf, hx, he⟩ := hcover c hc
      exact ⟨i, hc, x, f, hf, hx, he⟩
  refine hsum.trans (Finset.sum_le_sum fun i _ => ?_)
  refine centralTwo_classes_ncard_le_forward_roots (F i) (C i) (roots i) (root i) (step i)
    (realizes i) (hmove i) (hblock i) (hchecks i) ?_ (hunique i) ?_
  · intro x f hf hroot' hx hc
    exact hroot i hf hroot' hx hc.1
  · intro c hc
    exact hc.2

end Erdos1160

/-- info: 'Erdos1160.centralTwo_classes_ncard_le_indexed_forward_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralTwo_classes_ncard_le_indexed_forward_roots
