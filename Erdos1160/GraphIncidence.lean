module

public import Erdos1160.GraphComponentStabilizer

/-! # The graph attached to a transitive subgroup incidence relation -/

@[expose] public section

open MulAction

namespace Erdos1160.Order25920

variable {G V E : Type*} [Group G] [MulAction G V] [MulAction G E]

/-- Two different vertices are adjacent if they share an incident edge. -/
def incidentGraph (I : V → E → Prop) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ e, I v e ∧ I w e
  symm := ⟨fun _ _ ⟨h,e,hv,hw⟩ => ⟨h.symm,e,hw,hv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {I : V → E → Prop}

private theorem unique_other_endpoint (two : ∀ e, {v | I v e}.ncard = 2)
    {v w x : V} {e : E} (hv : I v e) (hw : I w e) (hx : I x e)
    (hvw : v ≠ w) (hvx : v ≠ x) : w = x := by
  obtain ⟨a,b,_,he⟩ := Set.ncard_eq_two.mp (two e)
  have mem (z : V) (hz : I z e) : z = a ∨ z = b :=
    show z ∈ ({a,b} : Set V) from he ▸ hz
  rcases mem v hv with rfl | rfl <;> rcases mem w hw with rfl | rfl <;>
    rcases mem x hx with rfl | rfl <;> first | rfl | contradiction

/-- Distinct incident edges through a vertex give distinct neighbors. -/
theorem incidentGraph_four (two : ∀ e, {v | I v e}.ncard = 2)
    (four : ∀ v, {e | I v e}.ncard = 4)
    (linear : ∀ {v w e f}, v ≠ w → I v e → I w e → I v f → I w f → e = f)
    (v : V) : ((incidentGraph I).neighborSet v).ncard = 4 := by
  classical
  let N := (incidentGraph I).neighborSet v
  let F := {e | I v e}
  have adj (w : N) : v ≠ w.val ∧ ∃ e, I v e ∧ I w.val e := w.property
  let edge (w : N) := Classical.choose (adj w).2
  have spec (w : N) : I v (edge w) ∧ I w.val (edge w) := Classical.choose_spec (adj w).2
  let f (w : N) : F := ⟨edge w,(spec w).1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro w x h
      have he : edge w = edge x := congrArg Subtype.val h
      apply Subtype.ext
      exact unique_other_endpoint two (spec w).1 (spec w).2 (he.symm ▸ (spec x).2)
        (adj w).1 (adj x).1
    · intro e
      obtain ⟨w,hw,hne⟩ := Set.exists_ne_of_one_lt_ncard
        (show 1 < {w | I w e.val}.ncard by rw [two]; decide) v
      let x : N := ⟨w,hne.symm,e.val,e.property,hw⟩
      exact ⟨x,Subtype.ext (linear hne.symm (spec x).1 (spec x).2 e.property hw)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).trans (four v)

/-- An incidence-preserving action preserves the associated graph. -/
theorem incidentGraph_preserves (hinv : ∀ (g : G) {v e}, I v e → I (g • v) (g • e)) :
    PreservesAdj G V (incidentGraph I) where
  adj_smul g _ _ h := by
    obtain ⟨hne,e,hv,hw⟩ := h
    exact ⟨fun eq => hne ((MulAction.injective g) eq), g • e,hinv g hv,hinv g hw⟩

/-- Transitivity on incident vertex-edge pairs implies transitivity on directed edges. -/
theorem incidentGraph_arcs (two : ∀ e, {v | I v e}.ncard = 2)
    (hinv : ∀ (g : G) {v e}, I v e → I (g • v) (g • e))
    (flags : ∀ {v w e f}, I v e → I w f → ∃ g : G, g • v = w ∧ g • e = f) :
    let := incidentGraph_preserves hinv
    IsPretransitive G (DirectedEdge (incidentGraph I)) := by
  let := incidentGraph_preserves hinv
  constructor
  rintro ⟨⟨v,w⟩,hne,e,hv,hw⟩ ⟨⟨x,y⟩,hne',f,hx,hy⟩
  obtain ⟨g,gv,ge⟩ := flags hv hx
  refine ⟨g,Subtype.ext (Prod.ext gv ?_)⟩
  exact unique_other_endpoint two hx (ge ▸ hinv g hw) hy
    (gv ▸ (fun eq => hne ((MulAction.injective g) eq))) hne'

end Erdos1160.Order25920
