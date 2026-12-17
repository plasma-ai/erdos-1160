module

public import Erdos1160.GraphFourArcSeparation
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # The odd distance layers give half the vertices of the graph -/

@[expose] public section

namespace Erdos1160.Order25920

variable {V : Type*} [Finite V] {graph : SimpleGraph V}

def FourArcSeparation (graph : SimpleGraph V) : Prop :=
  ∀ {r a b c d : V}, graph.Adj r a → graph.Adj a b → graph.Adj b c → graph.Adj c d →
    b ≠ r → c ≠ a → d ≠ b → ¬ shortConnection graph r d

private theorem next_neighbor (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    {p v : V} (h : graph.Adj p v) : ∃ w, graph.Adj v w ∧ w ≠ p := by
  have hc := Set.ncard_sdiff_singleton_of_mem (show p ∈ graph.neighborSet v from h.symm)
  rw [hreg] at hc
  exact (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (graph.neighborSet v \ {p}).ncard)

private theorem three_separated (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    (hsep : FourArcSeparation graph) {r a b c : V} (h₁ : graph.Adj r a)
    (h₂ : graph.Adj a b) (h₃ : graph.Adj b c) (n₂ : b ≠ r) (n₃ : c ≠ a) :
    c ≠ r ∧ ¬graph.Adj r c ∧ ¬∃ z, graph.Adj r z ∧ graph.Adj z c := by
  obtain ⟨d,hd,hn⟩ := next_neighbor hreg h₃
  have h := hsep h₁ h₂ h₃ hd n₂ n₃ hn
  refine ⟨?_,fun hc => h (Or.inr (Or.inr (Or.inl ⟨c,hc,hd⟩))),?_⟩
  · rintro rfl
    exact h (Or.inr (Or.inl hd))
  · rintro ⟨z,hz,hc⟩
    exact h (Or.inr (Or.inr (Or.inr ⟨z,c,hz,hc,hd⟩)))

private theorem no_triangles (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    (hsep : FourArcSeparation graph) {r a b : V} (h₁ : graph.Adj r a)
    (h₂ : graph.Adj a b) : ¬graph.Adj r b := by
  intro hb
  obtain ⟨c,hc,hn⟩ := next_neighbor hreg h₂
  exact (three_separated hreg hsep h₁ h₂ hc hb.ne.symm hn).2.2 ⟨b,hb,hc⟩

private theorem unique_third (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    (hsep : FourArcSeparation graph) (r : V) : Function.Injective (thirdStep graph r).last := by
  rintro ⟨⟨⟨a,ha⟩,⟨b,hb,nb⟩⟩,⟨c,hc,nc⟩⟩ ⟨⟨⟨x,hx⟩,⟨y,hy,ny⟩⟩,⟨z,hz,nz⟩⟩ h
  change c = z at h
  subst z
  have hby : b = y := by
    by_contra ne
    exact hsep ha hb hc (show graph.Adj y c from hz).symm nb nc (Ne.symm ne)
      (Or.inr (Or.inr (Or.inl ⟨x,hx,hy⟩)))
  subst y
  have hax : a = x := by
    by_contra ne
    exact (three_separated hreg hsep ha hb (show graph.Adj x b from hy).symm nb
      (Ne.symm ne)).2.1 hx
  subst x
  rfl

/-- The vertices at the end of one or three edges form an independent set of size 40. -/
theorem independent_forty (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    (hsep : FourArcSeparation graph) (r : V) :
    ∃ S : Set V, S.ncard = 40 ∧ ∀ x ∈ S, ∀ y ∈ S, ¬graph.Adj x y := by
  let A := graph.neighborSet r
  let B := (thirdStep graph r).values
  have hthree {v : V} (hv : v ∈ B) : ¬graph.Adj r v ∧ ¬∃ z, graph.Adj r z ∧ graph.Adj z v := by
    obtain ⟨⟨⟨⟨a,ha⟩,⟨b,hb,nb⟩⟩,⟨c,hc,nc⟩⟩,rfl⟩ := hv
    exact (three_separated hreg hsep ha hb hc nb nc).2
  have hdis : Disjoint A B := Set.disjoint_left.mpr (fun _ hx hy => (hthree hy).1 hx)
  have h₁ : Nat.card (graph.neighborSet r) = 4 := hreg r
  have h₂ := (firstStep graph r).card_next graph
    (fun a => (show graph.Adj r a.val from a.property).symm) hreg
  have h₃ := (secondStep graph r).card_next graph ((firstStep graph r).adjacent graph) hreg
  have hB : B.ncard = 36 := by
    change (Set.range (thirdStep graph r).last).ncard = _
    rw [Set.ncard_range_of_injective (unique_third hreg hsep r)]
    omega
  refine ⟨A ∪ B,?_,?_⟩
  · rw [Set.ncard_union_eq hdis,hB,show A.ncard = 4 from hreg r]
  · intro x hx y hy edge
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact no_triangles hreg hsep hx edge hy
    · exact (hthree hy).2 ⟨x,hx,edge⟩
    · exact (hthree hx).2 ⟨y,hy,edge.symm⟩
    · obtain ⟨⟨⟨⟨a,ha⟩,⟨b,hb,nb⟩⟩,⟨c,hc,nc⟩⟩,rfl⟩ := hx
      have ne : y ≠ b := fun he => (hthree hy).2 ⟨a,ha,he.symm ▸ hb⟩
      exact hsep ha hb hc edge nb nc ne (mem_firstThree_iff_short.mp (Or.inr hy))

/-- A regular finite graph with an independent half of its vertices is bipartite. -/
theorem bipartite_of_independent_half (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    (hV : Nat.card V = 80) (S : Set V) (hS : S.ncard = 40)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬graph.Adj x y) : graph.IsBipartiteWith S Sᶜ := by
  classical
  let F (T : Set V) := Σ x : T, graph.neighborSet x.val
  have hF (T : Set V) : Nat.card (F T) = T.ncard * 4 := by
    let := Fintype.ofFinite T
    have h (x : T) : Nat.card (graph.neighborSet x.val) = 4 := hreg x.val
    change Nat.card (Σ x : T, graph.neighborSet x.val) = _
    rw [Nat.card_sigma]
    simp only [h]
    simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcompl : Sᶜ.ncard = 40 := by rw [Set.ncard_compl,hV,hS]
  let rev (p : F S) : F Sᶜ :=
    ⟨⟨p.2.val,fun bad => hind _ p.1.property _ bad p.2.property⟩,
      ⟨p.1.val,(show graph.Adj _ _ from p.2.property).symm⟩⟩
  have hinj : Function.Injective rev := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ he
    have hbd : b = d := congrArg (fun q : F Sᶜ => q.1.val) he
    have hac : a = c := congrArg (fun q : F Sᶜ => q.2.val) he
    subst c d
    rfl
  have hsur := ((Nat.bijective_iff_injective_and_card rev).mpr
    ⟨hinj,by rw [hF,hF,hS,hcompl]⟩).surjective
  refine ⟨disjoint_compl_right,?_⟩
  intro x y edge
  by_cases hx : x ∈ S
  · exact Or.inl ⟨hx,fun hy => hind _ hx _ hy edge⟩
  · let q : F Sᶜ := ⟨⟨x,hx⟩,⟨y,edge⟩⟩
    obtain ⟨p,hp⟩ := hsur q
    have e : p.1.val = y := congrArg (fun z : F Sᶜ => z.2.val) hp
    exact Or.inr ⟨hx,e ▸ p.1.property⟩

end Erdos1160.Order25920
