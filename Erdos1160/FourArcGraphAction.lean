module

public import Erdos1160.ArcShiftLayer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card

/-! # Four-arc transitivity for the degree-80 action -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

/-- A group action on a graph's vertices preserves its adjacency relation. -/
class PreservesAdj (G V : Type*) [Group G] [MulAction G V] (graph : SimpleGraph V) : Prop where
  adj_smul : ∀ (g : G) {v w}, graph.Adj v w → graph.Adj (g • v) (g • w)

abbrev DirectedEdge {V : Type*} (graph : SimpleGraph V) := {p : V × V // graph.Adj p.1 p.2}

variable {G V : Type*} [Group G] [MulAction G V] {graph : SimpleGraph V}
    [PreservesAdj G V graph]

instance : MulAction G (DirectedEdge graph) where
  smul g p := ⟨(g • p.val.1,g • p.val.2),PreservesAdj.adj_smul g p.property⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul G _) (one_smul G _))
  mul_smul g h _ := Subtype.ext (Prod.ext (mul_smul g h _) (mul_smul g h _))

private theorem card_other_neighbors (hreg : ∀ v, (graph.neighborSet v).ncard = 4)
    {x v : V} (hv : graph.Adj x v) :
    (graph.neighborSet x \ {v}).ncard = 3 := by
  rw [Set.ncard_sdiff_singleton_of_mem (show v ∈ graph.neighborSet x from hv), hreg]

/-- The first arc layer consists of directed edges, with immediate returns excluded. -/
def edgeLayer [Finite V] (hreg : ∀ v, (graph.neighborSet v).ncard = 4) :
    ArcLayer G V (DirectedEdge graph) graph where
  last p := p.val.2
  previous p := p.val.1
  step p q := p.val.2 = q.val.1 ∧ q.val.2 ≠ p.val.1
  last_smul _ _ := rfl
  step_smul g _ _ h := ⟨congrArg (g • ·) h.1, fun he => h.2 ((MulAction.injective g) he)⟩
  overlap _ _ h := h.1
  next p v hadj hne := ⟨⟨(p.val.2,v),hadj⟩, ⟨rfl,hne⟩, rfl⟩
  back p := by
    have hc := card_other_neighbors hreg p.property
    obtain ⟨v, hv, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (graph.neighborSet p.val.1 \ {p.val.2}).ncard by omega)
    exact ⟨⟨(v,p.val.1),(show graph.Adj _ _ from hv).symm⟩, ⟨rfl,Ne.symm he⟩, rfl⟩
  three p := by
    let e : {q : DirectedEdge graph // p.val.2 = q.val.1 ∧ q.val.2 ≠ p.val.1} ≃
        (graph.neighborSet p.val.2 \ {p.val.1} : Set V) :=
      { toFun := fun q => ⟨q.val.val.2,
          (congrArg (fun z => graph.Adj z q.val.val.2) q.property.1).mpr q.val.property, q.property.2⟩
        invFun := fun v => ⟨⟨(p.val.2,v.val),v.property.1⟩,rfl,v.property.2⟩
        left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext q.property.1 rfl))
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (card_other_neighbors hreg (p.property.symm))

theorem card_directed_edges [Finite V] (hreg : ∀ v, (graph.neighborSet v).ncard = 4) :
    Nat.card (DirectedEdge graph) = Nat.card V * 4 := by
  classical
  let e : DirectedEdge graph ≃ Σ v : V, graph.neighborSet v :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite V
  have hc (v : V) : Nat.card (graph.neighborSet v) = 4 := hreg v
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hc]
  simp [Nat.card_eq_fintype_card]

private theorem stabilizer_size {A : Type*} [MulAction G A] [IsPretransitive G A] (a : A) :
    Nat.card A * Nat.card (stabilizer G a) = Nat.card G := by
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup G a)
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_congr (Equiv.Set.univ A)] at h
  exact h

omit [PreservesAdj G V graph] in
private theorem extend_of_card {A : Type*} [Finite A] [Finite G] [MulAction G A]
    [IsPretransitive G A] [FaithfulSMul G V] (L : ArcLayer G V A graph)
    (hconn : graph.Preconnected) {k : ℕ} (hk : 0 < k) (hA : 0 < Nat.card A)
    (hG : Nat.card G = Nat.card A * 3 ^ k) : IsPretransitive G L.Shift := by
  have hs (a : A) : Nat.card (stabilizer G a) = 3 ^ k :=
    Nat.eq_of_mul_eq_mul_left hA ((stabilizer_size a).trans hG)
  let a := Classical.choice (Nat.card_pos_iff.mp hA).1
  apply L.pretransitive_shift hconn (fun a => IsPGroup.of_card (hs a)) a
  intro h
  have he := hs a
  rw [h, card_bot] at he
  exact (Nat.one_lt_pow (by omega) (by decide : 1 < 3)).ne he

/-- For a faithful arc-transitive group of order 25920 on a connected
four-regular graph with 80 vertices, every directed four-arc is equivalent. -/
theorem pretransitive_four_arcs [Finite G] [Finite V] [FaithfulSMul G V]
    [IsPretransitive G (DirectedEdge graph)] (hconn : graph.Preconnected)
    (hreg : ∀ v, (graph.neighborSet v).ncard = 4) (hV : Nat.card V = 80)
    (hG : Nat.card G = 25920) :
    IsPretransitive G ((edgeLayer (G := G) hreg).extend.extend.Shift) := by
  let E := edgeLayer (G := G) hreg
  have h1 : Nat.card (DirectedEdge graph) = 320 := (card_directed_edges hreg).trans (by rw [hV])
  let : IsPretransitive G E.Shift := extend_of_card E hconn (k := 4) (by decide)
    (by rw [h1]; decide) (by rw [h1,hG]; decide)
  have h2 : Nat.card E.Shift = 960 := E.card_shift.trans (by rw [h1])
  let : IsPretransitive G E.extend.Shift := extend_of_card E.extend hconn (k := 3)
    (by decide) (by rw [h2]; decide) (by rw [h2,hG]; decide)
  have h3 : Nat.card E.extend.Shift = 2880 := E.extend.card_shift.trans (by rw [h2])
  exact extend_of_card E.extend.extend hconn (k := 2) (by decide)
    (by rw [h3]; decide) (by rw [h3,hG]; decide)

end Erdos1160.Order25920
