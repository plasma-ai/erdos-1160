module

public import Erdos1160.GraphOddLayer
import Mathlib.GroupTheory.Index

/-! # The stabilizer of a half of the degree-80 graph has index two -/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [MulAction G V] {graph : SimpleGraph V}
    [PreservesAdj G V graph]

private theorem translates_of_half (hconn : graph.Preconnected) {S : Set V}
    (hbi : graph.IsBipartiteWith S Sᶜ) (r : V) (g : G) : g • S = S ∨ g • S = Sᶜ := by
  classical
  have opp {v w : V} (adj : graph.Adj v w) : w ∈ S ↔ v ∉ S := by
    have h := hbi.mem_of_adj adj
    simp only [Set.mem_compl_iff] at h
    tauto
  have same (v : V) : (v ∈ g • S ↔ v ∈ S) ↔ (r ∈ g • S ↔ r ∈ S) := by
    have p := (graph.reachable_iff_reflTransGen r v).mp (hconn _ _)
    induction p with
    | refl => rfl
    | tail _ edge ih =>
      rw [Set.mem_smul_set_iff_inv_smul_mem] at ih ⊢
      rw [opp edge, opp (PreservesAdj.adj_smul g⁻¹ edge)]
      tauto
  by_cases h : r ∈ g • S ↔ r ∈ S
  · exact Or.inl (Set.ext (fun v => (same v).mpr h))
  · refine Or.inr (Set.ext (fun v => ?_))
    have hv := mt (same v).mp h
    simp only [Set.mem_compl_iff]
    tauto

/-- Reversing a single arc exchanges the halves, and every translate is a half. -/
theorem index_two_of_bipartite [IsPretransitive G (DirectedEdge graph)]
    (hconn : graph.Preconnected) {S : Set V} (hbi : graph.IsBipartiteWith S Sᶜ)
    {r v : V} (hr : r ∈ S) (adj : graph.Adj r v) : (stabilizer G S).index = 2 := by
  have hv : v ∉ S := hbi.mem_of_mem_adj hr adj
  let a : DirectedEdge graph := ⟨(r,v),adj⟩
  let b : DirectedEdge graph := ⟨(v,r),adj.symm⟩
  obtain ⟨g,hg⟩ := exists_smul_eq G a b
  have gr : g • r = v := congrArg (fun z : DirectedEdge graph => z.val.1) hg
  have hgS : g • S ≠ S := by
    intro he
    apply hv
    rw [← gr, ← he]
    exact Set.smul_mem_smul_set hr
  have hcompl := (translates_of_half hconn hbi r g).resolve_left hgS
  have he : orbit G S = {S,Sᶜ} := by
    ext T
    constructor
    · rintro ⟨k,rfl⟩
      exact translates_of_half hconn hbi r k
    · rintro (h | h)
      · change T = S at h
        subst T
        exact mem_orbit_self S
      · change T = Sᶜ at h
        subst T
        exact ⟨g,hcompl⟩
  rw [index_stabilizer,he,Set.ncard_pair (fun h => hgS (hcompl.trans h.symm))]

/-- The hypothetical connected degree-80 action gives a subgroup of index two. -/
theorem index_two_of_order25920_graph [Finite G] [Finite V] [FaithfulSMul G V]
    [IsPretransitive G (DirectedEdge graph)] (hconn : graph.Preconnected)
    (hreg : ∀ v, (graph.neighborSet v).ncard = 4) (hV : Nat.card V = 80)
    (hG : Nat.card G = 25920) : ∃ H : Subgroup G, H.index = 2 := by
  obtain ⟨r⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
  have sep : FourArcSeparation graph := fun e₁ e₂ e₃ e₄ n₂ n₃ n₄ =>
    no_short_four_arc (G := G) hconn hreg hV hG e₁ e₂ e₃ e₄ n₂ n₃ n₄
  obtain ⟨S,hS,hind⟩ := independent_forty hreg sep r
  have bi := bipartite_of_independent_half hreg hV S hS hind
  obtain ⟨u,hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < S.ncard)
  obtain ⟨v,hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (by rw [hreg]; decide : 0 < (graph.neighborSet u).ncard)
  exact ⟨_, index_two_of_bipartite hconn bi hu (show graph.Adj u v from hv)⟩

end Erdos1160.Order25920
