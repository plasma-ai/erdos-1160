module

public import Erdos1160.ArcExtensionTransitivity

/-! # Successive layers of directed arcs -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

/-- Arc endpoints and one-step shifts in a graph of degree four. -/
structure ArcLayer (G V A : Type*) [Group G] [MulAction G V] [MulAction G A]
    (graph : SimpleGraph V) where
  last : A → V
  previous : A → V
  step : A → A → Prop
  last_smul : ∀ (g : G) a, last (g • a) = g • last a
  step_smul : ∀ (g : G) a b, step a b → step (g • a) (g • b)
  overlap : ∀ a b, step a b → last a = previous b
  next : ∀ a v, graph.Adj (last a) v → v ≠ previous a → ∃ b, step a b ∧ last b = v
  back : ∀ a, ∃ b, step b a ∧ last b = previous a
  three : ∀ a, ({b | step a b} : Set A).ncard = 3

namespace ArcLayer

variable {G V A : Type*} [Group G] [MulAction G V] [MulAction G A]
    {graph : SimpleGraph V} (L : ArcLayer G V A graph)

/-- Two successive overlapping arcs encode their extension by one edge. -/
abbrev Shift := {p : A × A // L.step p.1 p.2}

instance : MulAction G L.Shift where
  smul g s := ⟨(g • s.val.1, g • s.val.2), L.step_smul g _ _ s.property⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul G _) (one_smul G _))
  mul_smul g h _ := Subtype.ext (Prod.ext (mul_smul g h _) (mul_smul g h _))

/-- Shifting a pair of arcs forgets the first member and appends a new one. -/
def extend : ArcLayer G V L.Shift graph where
  last s := L.last s.val.2
  previous s := L.previous s.val.2
  step s t := s.val.2 = t.val.1
  last_smul g s := L.last_smul g s.val.2
  step_smul g _ _ h := congrArg (g • ·) h
  overlap _ t h := h.symm ▸ L.overlap _ _ t.property
  next s v hadj hne := by
    obtain ⟨b, hb, hv⟩ := L.next s.val.2 v hadj hne
    exact ⟨⟨(s.val.2,b),hb⟩, rfl, hv⟩
  back s := by
    obtain ⟨b, hb, _⟩ := L.back s.val.1
    exact ⟨⟨(b,s.val.1),hb⟩, rfl, L.overlap _ _ s.property⟩
  three s := by
    let e : {t : L.Shift // s.val.2 = t.val.1} ≃ {b : A // L.step s.val.2 b} :=
      { toFun := fun t => ⟨t.val.val.2,(congrArg (fun z => L.step z t.val.val.2) t.property).mpr t.val.property⟩
        invFun := fun b => ⟨⟨(s.val.2,b.val),b.property⟩,rfl⟩
        left_inv := fun t => Subtype.ext (Subtype.ext (Prod.ext t.property rfl))
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (L.three s.val.2)

theorem card_shift [Finite A] : Nat.card L.Shift = Nat.card A * 3 := by
  classical
  let e : L.Shift ≃ Σ a : A, {b : A // L.step a b} :=
    { toFun := fun s => ⟨s.val.1,⟨s.val.2,s.property⟩⟩
      invFun := fun s => ⟨(s.1,s.2.val),s.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite A
  have hc (a : A) : Nat.card {b : A // L.step a b} = 3 := L.three a
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hc]
  simp [Nat.card_eq_fintype_card]

theorem pretransitive_shift [Finite G] [Finite A] [FaithfulSMul G V] [IsPretransitive G A]
    (hconn : graph.Preconnected) (hgroup : ∀ a : A, IsPGroup 3 (stabilizer G a))
    (a : A) (hne : stabilizer G a ≠ ⊥) : IsPretransitive G L.Shift := by
  constructor
  intro s t
  obtain ⟨g, h1, h2⟩ := transitive_on_shifts_of_three_group_stabilizers graph hconn
    L.last L.previous L.step L.last_smul L.step_smul L.next L.back L.three hgroup a hne
    _ _ _ _ s.property t.property
  exact ⟨g, Subtype.ext (Prod.ext h1 h2)⟩

end ArcLayer

end Erdos1160.Order25920
