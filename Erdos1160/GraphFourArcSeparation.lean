module

public import Erdos1160.GraphForwardWalks

/-! # Four consecutive nonbacktracking edges have no shorter connection -/

@[expose] public section

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [MulAction G V] {graph : SimpleGraph V}

/-- Two vertices are joined by at most three edges. -/
def shortConnection (graph : SimpleGraph V) (r y : V) : Prop :=
  y = r ∨ graph.Adj r y ∨
  (∃ a, graph.Adj r a ∧ graph.Adj a y) ∨
  ∃ a b, graph.Adj r a ∧ graph.Adj a b ∧ graph.Adj b y

theorem mem_firstThree_iff_short {r y : V} :
    y ∈ firstThree graph r ↔ shortConnection graph r y := by
  constructor
  · intro h
    rcases h with ((h | ⟨a,rfl⟩) | ⟨a,rfl⟩) | ⟨a,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl a.property)
    · exact Or.inr (Or.inr (Or.inl ⟨_,a.1.property,a.2.property.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_,_,a.1.1.property,a.1.2.property.1,a.2.property.1⟩))
  · rintro (rfl | h | ⟨a,ha,hy⟩ | ⟨a,b,ha,hb,hy⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨y,h⟩,rfl⟩))
    · by_cases he : y = r
      · exact Or.inl (Or.inl (Or.inl he))
      · exact Or.inl (Or.inr ⟨⟨⟨a,ha⟩,⟨y,hy,he⟩⟩,rfl⟩)
    · by_cases he : b = r
      · subst b
        exact Or.inl (Or.inl (Or.inr ⟨⟨y,hy⟩,rfl⟩))
      by_cases he' : y = a
      · subst y
        exact Or.inl (Or.inl (Or.inr ⟨⟨a,ha⟩,rfl⟩))
      exact Or.inr ⟨⟨⟨⟨a,ha⟩,⟨b,hb,he⟩⟩,⟨y,hy,he'⟩⟩,rfl⟩

private theorem short_smul [PreservesAdj G V graph] (g : G) {r y : V}
    (h : shortConnection graph r y) : shortConnection graph (g • r) (g • y) := by
  rcases h with rfl | h | ⟨a,ha,hy⟩ | ⟨a,b,ha,hb,hy⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (PreservesAdj.adj_smul g h))
  · exact Or.inr (Or.inr (Or.inl ⟨g • a, PreservesAdj.adj_smul g ha, PreservesAdj.adj_smul g hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨g • a,g • b, PreservesAdj.adj_smul g ha,
      PreservesAdj.adj_smul g hb, PreservesAdj.adj_smul g hy⟩))

variable [Finite V] [PreservesAdj G V graph]

private def from_four_edges (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    {r a b c d : V} (h₁ : graph.Adj r a) (h₂ : graph.Adj a b) (h₃ : graph.Adj b c)
    (h₄ : graph.Adj c d) (n₂ : b ≠ r) (n₃ : c ≠ a) (n₄ : d ≠ b) :
    (edgeLayer (G := G) hreg).extend.extend.Shift := by
  let E := edgeLayer (G := G) hreg
  let e₁ : DirectedEdge graph := ⟨(r,a),h₁⟩
  let e₂ : DirectedEdge graph := ⟨(a,b),h₂⟩
  let e₃ : DirectedEdge graph := ⟨(b,c),h₃⟩
  let e₄ : DirectedEdge graph := ⟨(c,d),h₄⟩
  let p : E.Shift := ⟨(e₁,e₂),rfl,n₂⟩
  let q : E.Shift := ⟨(e₂,e₃),rfl,n₃⟩
  let s : E.Shift := ⟨(e₃,e₄),rfl,n₄⟩
  let u : E.extend.Shift := ⟨(p,q),rfl⟩
  let v : E.extend.Shift := ⟨(q,s),rfl⟩
  exact ⟨(u,v),rfl⟩

/-- Four consecutive edges without an immediate return have endpoints
that cannot be joined by a walk of length at most three. -/
theorem no_short_four_arc [Finite G] [FaithfulSMul G V]
    [MulAction.IsPretransitive G (DirectedEdge graph)] (hconn : graph.Preconnected)
    (hreg : ∀ v, (graph.neighborSet v).ncard = 4) (hV : Nat.card V = 80)
    (hG : Nat.card G = 25920) {r a b c d : V}
    (h₁ : graph.Adj r a) (h₂ : graph.Adj a b) (h₃ : graph.Adj b c)
    (h₄ : graph.Adj c d) (n₂ : b ≠ r) (n₃ : c ≠ a) (n₄ : d ≠ b) :
    ¬ shortConnection graph r d := by
  obtain ⟨p,hp⟩ := exists_fourth_outside graph r hconn hreg hV
  let C := (edgeLayer (G := G) hreg).extend.extend.Shift
  let : MulAction.IsPretransitive G C := pretransitive_four_arcs hconn hreg hV hG
  let s : C := from_four_edges (G := G) hreg h₁ h₂ h₃ h₄ n₂ n₃ n₄
  let t : C := from_four_edges (G := G) hreg p.1.1.1.property
    p.1.1.2.property.1 p.1.2.property.1 p.2.property.1
    p.1.1.2.property.2 p.1.2.property.2 p.2.property.2
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G s t
  have hs : g • r = r := congrArg (fun z : C => z.val.1.val.1.val.1.val.1) hg
  have ht : g • d = (fourthStep graph r).last p :=
    congrArg (fun z : C => z.val.2.val.2.val.2.val.2) hg
  intro bad
  apply hp
  exact mem_firstThree_iff_short.mpr (by simpa only [hs,ht] using short_smul g bad)

end Erdos1160.Order25920
