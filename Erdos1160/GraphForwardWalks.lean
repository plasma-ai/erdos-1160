module

public import Erdos1160.FourArcGraphAction
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Rooted nonbacktracking walks through four edges -/

@[expose] public section

namespace Erdos1160.Order25920

variable {V : Type*} (graph : SimpleGraph V)

structure Endpoints (A : Type*) where
  previous : A → V
  last : A → V

namespace Endpoints

variable {A : Type*} (T : Endpoints (V := V) A)

abbrev Next := Σ a : A, ↥(graph.neighborSet (T.last a) \ {T.previous a} : Set V)

def advance : Endpoints (V := V) (T.Next graph) where
  previous p := T.last p.1
  last p := p.2.val

def values : Set V := Set.range T.last

theorem card_next [Finite A] [Finite V] (h : ∀ a, graph.Adj (T.last a) (T.previous a))
    (hreg : ∀ v, (graph.neighborSet v).ncard = 4) :
    Nat.card (T.Next graph) = Nat.card A * 3 := by
  classical
  let := Fintype.ofFinite A
  have hc (a : A) : Nat.card (graph.neighborSet (T.last a) \ {T.previous a} : Set V) = 3 := by
    change (_ : Set V).ncard = 3
    rw [Set.ncard_sdiff_singleton_of_mem (show T.previous a ∈ graph.neighborSet (T.last a) from h a),
      hreg]
  change Nat.card (Σ a : A, ↥(graph.neighborSet (T.last a) \ {T.previous a} : Set V)) = _
  rw [Nat.card_sigma]
  simp only [hc]
  simp [Nat.card_eq_fintype_card]

theorem adjacent (s : T.Next graph) : graph.Adj ((T.advance graph).last s) ((T.advance graph).previous s) :=
  (show graph.Adj (T.last s.1) s.2.val from s.2.property.1).symm

theorem card_values_le [Finite A] : T.values.ncard ≤ Nat.card A :=
  Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

end Endpoints

def firstStep (r : V) : Endpoints (V := V) (graph.neighborSet r) where
  previous _ := r
  last a := a.val

abbrev secondStep (r : V) := (firstStep graph r).advance graph
abbrev thirdStep (r : V) := (secondStep graph r).advance graph
abbrev fourthStep (r : V) := (thirdStep graph r).advance graph

def firstThree (r : V) : Set V :=
  (({r} ∪ (firstStep graph r).values) ∪ (secondStep graph r).values) ∪ (thirdStep graph r).values

private theorem ncard_firstThree [Finite V] (r : V) (hreg : ∀ v, (graph.neighborSet v).ncard = 4) :
    (firstThree graph r).ncard ≤ 53 := by
  have h₁ : Nat.card (graph.neighborSet r) = 4 := hreg r
  have h₂ := (firstStep graph r).card_next graph
    (fun a => (show graph.Adj r a.val from a.property).symm) hreg
  have h₃ := (secondStep graph r).card_next graph ((firstStep graph r).adjacent graph) hreg
  have b₁ := (firstStep graph r).card_values_le
  have b₂ := (secondStep graph r).card_values_le
  have b₃ := (thirdStep graph r).card_values_le
  have h := Set.ncard_union_le (({r} ∪ (firstStep graph r).values) ∪ (secondStep graph r).values)
    (thirdStep graph r).values
  have h' := Set.ncard_union_le ({r} ∪ (firstStep graph r).values) (secondStep graph r).values
  have h'' := Set.ncard_union_le ({r} : Set V) (firstStep graph r).values
  rw [Set.ncard_singleton] at h''
  change (firstThree graph r).ncard ≤ _ at h
  omega

theorem mem_firstThree_of_adj {r x y : V} (hx : x ∈ firstThree graph r) (hy : graph.Adj x y) :
    y ∈ firstThree graph r ∨ y ∈ (fourthStep graph r).values := by
  rcases hx with ((hx | ⟨a,rfl⟩) | ⟨a,rfl⟩) | ⟨a,rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨y,hy⟩,rfl⟩)))
  · by_cases he : y = r
    · exact Or.inl (Or.inl (Or.inl (Or.inl he)))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨a,⟨y,hy,he⟩⟩,rfl⟩))
  · by_cases he : y = (secondStep graph r).previous a
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a.1,he.symm⟩)))
    · exact Or.inl (Or.inr ⟨⟨a,⟨y,hy,he⟩⟩,rfl⟩)
  · by_cases he : y = (thirdStep graph r).previous a
    · exact Or.inl (Or.inl (Or.inr ⟨a.1,he.symm⟩))
    · exact Or.inr ⟨⟨a,⟨y,hy,he⟩⟩,rfl⟩

/-- Some nonbacktracking four-step path reaches beyond the first three layers. -/
theorem exists_fourth_outside [Finite V] (r : V) (hc : graph.Preconnected)
    (hreg : ∀ v, (graph.neighborSet v).ncard = 4) (hV : Nat.card V = 80) :
    ∃ p : (thirdStep graph r).Next graph, (fourthStep graph r).last p ∉ firstThree graph r := by
  by_contra! hall
  have closed {x y : V} (hx : x ∈ firstThree graph r) (hy : graph.Adj x y) : y ∈ firstThree graph r := by
    rcases mem_firstThree_of_adj graph hx hy with h | ⟨p,rfl⟩
    · exact h
    · exact hall p
  have every (x : V) : x ∈ firstThree graph r := by
    have h := (graph.reachable_iff_reflTransGen r x).mp (hc _ _)
    induction h with
    | refl => exact Or.inl (Or.inl (Or.inl rfl))
    | tail _ hy ih => exact closed ih hy
  have he : firstThree graph r = Set.univ := Set.eq_univ_of_forall every
  have h := ncard_firstThree graph r hreg
  rw [he, Set.ncard_univ, hV] at h
  omega

end Erdos1160.Order25920
