module

public import Erdos1160.TerminalSylowMarking

/-! # Finite groups with marked embeddings -/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

/-- A group with one embedding from each prescribed group. -/
structure InjectivelyMarkedGroup (A : FiniteGrp.{0} → Prop) (n : ℕ)
    {I : Type*} (P : I → Type*) [∀ i, Group (P i)] extends GroupWithMarks A n P where
  mark_injective : ∀ i, Function.Injective (mark i)

/-- Preserving the marks is the same equivalence for injective markings. -/
def injectivelyMarkedGroupSetoid (A : FiniteGrp.{0} → Prop) (n : ℕ)
    {I : Type*} (P : I → Type*) [∀ i, Group (P i)] : Setoid (InjectivelyMarkedGroup A n P) :=
  Setoid.comap InjectivelyMarkedGroup.toGroupWithMarks (groupWithMarksSetoid A n P)

abbrev InjectivelyMarkedGroupClass (A : FiniteGrp.{0} → Prop) (n : ℕ)
    {I : Type*} (P : I → Type*) [∀ i, Group (P i)] :=
  Quotient (injectivelyMarkedGroupSetoid A n P)

/-- The group class obtained by forgetting the embeddings. -/
def InjectivelyMarkedGroupClass.forget {A : FiniteGrp.{0} → Prop} {n : ℕ}
    {I : Type*} {P : I → Type*} [∀ i, Group (P i)] :
    InjectivelyMarkedGroupClass A n P → Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.lift (fun G => cls G.group) (fun G H h => (cls_eq_iff G.group H.group).mpr ⟨h.choose⟩)

end Erdos1160
