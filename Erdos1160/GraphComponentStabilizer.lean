module

public import Erdos1160.GraphColorStabilizer

/-! # Stabilizers of connected components in a transitive action -/

@[expose] public section

open MulAction

namespace Erdos1160.Order25920

variable {G V : Type*} [Group G] [MulAction G V] {graph : SimpleGraph V}
    [PreservesAdj G V graph]

private theorem reachable_smul (g : G) {a b : V} (h : graph.Reachable a b) :
    graph.Reachable (g • a) (g • b) := by
  have p := (graph.reachable_iff_reflTransGen a b).mp h
  clear h
  induction p with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ edge ih => exact ih.trans (PreservesAdj.adj_smul g edge).reachable

/-- The elements carrying a root into its component form a subgroup. -/
def componentStabilizer (G : Type*) [Group G] [MulAction G V] (graph : SimpleGraph V)
    [PreservesAdj G V graph] (r : V) : Subgroup G where
  carrier := {g | graph.Reachable r (g • r)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change graph.Reachable r ((a * b) • r)
    rw [mul_smul]
    exact ha.trans (reachable_smul a hb)
  inv_mem' := by
    intro a ha
    change graph.Reachable r (a⁻¹ • r)
    simpa only [inv_smul_smul] using (reachable_smul a⁻¹ ha).symm

/-- If a proper subgroup always has index above 40, every transitive
80-vertex graph with an edge is connected. -/
theorem preconnected_of_no_small_index [Finite G] [IsPretransitive G V]
    (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 < H.index) (hV : Nat.card V = 80)
    {r v : V} (edge : graph.Adj r v) : graph.Preconnected := by
  let H := componentStabilizer G graph r
  let K := stabilizer G r
  have incl : K ≤ H := by
    intro g hg
    change graph.Reachable r (g • r)
    change g • r = r at hg
    rw [hg]
  have strict : K < H := by
    refine lt_of_le_not_ge incl ?_
    obtain ⟨g,hg⟩ := exists_smul_eq G r v
    intro h
    have memH : g ∈ H := by
      change graph.Reachable r (g • r)
      rw [hg]
      exact edge.reachable
    have he : g • r = r := h memH
    exact edge.ne (he.symm.trans hg)
  have size : K.index = 80 := (index_stabilizer_of_transitive G r).trans hV
  have small : H.index ≤ 40 := by
    have hlt := Subgroup.index_strictAnti strict
    obtain ⟨k,hk⟩ := Subgroup.index_dvd_of_le incl
    rw [size] at hlt hk
    rcases k with _ | _ | k
    · simp at hk
    · omega
    · simp only [Nat.mul_succ] at hk
      omega
  have top : H = ⊤ := by by_contra h; exact (large H h).not_ge small
  have cover (u : V) : graph.Reachable r u := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G r u
    have hg : g ∈ H := top ▸ Subgroup.mem_top g
    exact hg
  exact fun a b => (cover a).symm.trans (cover b)

end Erdos1160.Order25920
