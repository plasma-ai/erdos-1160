module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

meta import Lean.Elab.Tactic.Omega

/-!
# The five blocks in the order-1440 graph

Once the distance-two layer has twelve vertices, edge counting makes the
three remaining vertices pairwise far apart. Together with the base vertex
they form one block of four.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} (Γ : SimpleGraph V)

/-- Distinct nonadjacent vertices that have a common neighbor. -/
def GraphDistanceTwo (x y : V) : Prop :=
  x ≠ y ∧ ¬ Γ.Adj x y ∧ ∃ z, Γ.Adj x z ∧ Γ.Adj y z

/-- Distinct vertices that are neither adjacent nor joined by a two-edge walk. -/
def GraphFar (x y : V) : Prop :=
  x ≠ y ∧ ¬ Γ.Adj x y ∧ ¬ ∃ z, Γ.Adj x z ∧ Γ.Adj y z

private theorem graphFar_symm {x y : V} (h : GraphFar Γ x y) : GraphFar Γ y x :=
  ⟨h.1.symm, fun hy => h.2.1 hy.symm,
    fun ⟨z, hy, hx⟩ => h.2.2 ⟨z, hx, hy⟩⟩

private theorem distanceTwo_of_adj_far_of_not_far {x y z : V}
    (hz : GraphFar Γ x z) (hyz : Γ.Adj y z) (hy : ¬ GraphFar Γ x y) :
    GraphDistanceTwo Γ x y := by
  have hxy : x ≠ y := fun h => hz.2.1 (by simpa only [h] using hyz)
  have hnxy : ¬ Γ.Adj x y := fun h => hz.2.2 ⟨y, h, hyz.symm⟩
  exact ⟨hxy, hnxy, Classical.byContradiction fun hc => hy ⟨hxy, hnxy, hc⟩⟩

/-- A connected graph with a far vertex has an edge from the distance-two
layer to the far layer. -/
theorem exists_graph_boundary_pair (hconn : Γ.Connected) {x z : V} (hz : GraphFar Γ x z) :
    ∃ y w, GraphDistanceTwo Γ x y ∧ GraphFar Γ x w ∧ Γ.Adj y w := by
  classical
  by_contra hnone
  have hstep {a b : V} (hab : Γ.Adj a b) (ha : ¬ GraphFar Γ x a) : ¬ GraphFar Γ x b := by
    intro hb
    exact hnone ⟨a, b, distanceTwo_of_adj_far_of_not_far Γ hb hab ha, hb, hab⟩
  have hwalk {a b : V} (p : Γ.Walk a b) : ¬ GraphFar Γ x a → ¬ GraphFar Γ x b := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hstep h ha)
  obtain ⟨p⟩ := hconn.preconnected x z
  exact hwalk p (fun hx => hx.1 rfl) hz

variable [Finite V]

/-- The base vertex, the first two layers, and the far layer partition the vertices. -/
theorem graph_layer_card (x : V) : Nat.card V = Nat.card (Γ.neighborSet x) +
    Nat.card {y // GraphDistanceTwo Γ x y} + Nat.card {z // GraphFar Γ x z} + 1 := by
  classical
  let N := Γ.neighborSet x
  let T := {y // GraphDistanceTwo Γ x y}
  let R := {z // GraphFar Γ x z}
  let f : Option (N ⊕ (T ⊕ R)) → V
    | none => x
    | some (.inl v) => v.val
    | some (.inr (.inl v)) => v.val
    | some (.inr (.inr v)) => v.val
  let g (v : V) : Option (N ⊕ (T ⊕ R)) :=
    if hx : v = x then none else
    if ha : Γ.Adj x v then some (.inl ⟨v, ha⟩) else
    if hc : ∃ z, Γ.Adj x z ∧ Γ.Adj v z then
      some (.inr (.inl ⟨v, Ne.symm hx, ha, hc⟩))
    else some (.inr (.inr ⟨v, Ne.symm hx, ha, hc⟩))
  let e : V ≃ Option (N ⊕ (T ⊕ R)) := {
    toFun := g
    invFun := f
    left_inv := by
      intro v
      by_cases hx : v = x
      · simp [g, f, hx]
      by_cases ha : Γ.Adj x v
      · simp [g, f, hx, ha]
      by_cases hc : ∃ z, Γ.Adj x z ∧ Γ.Adj v z
      · simp [g, f, hx, ha, hc]
      · simp [g, f, hx, ha, hc]
    right_inv := by
      rintro (_ | (v | (v | v)))
      · simp [g, f]
      · have ha : Γ.Adj x v.val := v.property
        simp [g, f, ha, (Γ.ne_of_adj ha).symm]
      · simp [g, f, v.property.1.symm, v.property.2.1, v.property.2.2]
        exact Subtype.ext rfl
      · simp [g, f, v.property.1.symm, v.property.2.1, v.property.2.2]
        exact Subtype.ext rfl }
  let : Fintype N := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  have he := Nat.card_congr e
  rw [Finite.card_option, Nat.card_sum, Nat.card_sum] at he
  simpa only [Nat.add_assoc] using he

/-- The base vertex, the neighbors, and the distance-two layer leave three
vertices in a graph on twenty vertices with the specified layer sizes. -/
theorem graph_far_card_three (x : V) (hV : Nat.card V = 20)
    (hdeg : Nat.card (Γ.neighborSet x) = 4) (hTwo : Nat.card {y // GraphDistanceTwo Γ x y} = 12) :
    Nat.card {z // GraphFar Γ x z} = 3 := by
  have he := graph_layer_card Γ x
  omega

/-- Every distance-two vertex has one far neighbor, and each far vertex has
only distance-two neighbors. -/
theorem graph_far_boundary_of_twenty_layers (hconn : Γ.Connected) (x : V)
    (hdeg : ∀ v : V, Nat.card (Γ.neighborSet v) = 4)
    (hTwo : Nat.card {y // GraphDistanceTwo Γ x y} = 12)
    (hFar : Nat.card {z // GraphFar Γ x z} = 3)
    (hconst : ∀ y y' : {y // GraphDistanceTwo Γ x y},
      Nat.card {z : {z // GraphFar Γ x z} // Γ.Adj y.val z.val} =
        Nat.card {z : {z // GraphFar Γ x z} // Γ.Adj y'.val z.val}) :
    (∀ y : {y // GraphDistanceTwo Γ x y}, ∃! z : {z // GraphFar Γ x z}, Γ.Adj y.val z.val) ∧
      (∀ z : {z // GraphFar Γ x z}, ∀ y : V, Γ.Adj z.val y → GraphDistanceTwo Γ x y) := by
  classical
  let T := {y // GraphDistanceTwo Γ x y}
  let R := {z // GraphFar Γ x z}
  let O (y : T) := {z : R // Γ.Adj y.val z.val}
  let A := Σ y : T, O y
  let B := Σ z : R, Γ.neighborSet z.val
  let f : A → B := fun a => ⟨a.2.val, ⟨a.1.val, a.2.property.symm⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨y, hy⟩, ⟨⟨z, hz⟩, hyz⟩⟩ ⟨⟨y', hy'⟩, ⟨⟨z', hz'⟩, hyz'⟩⟩ he
    have hzz : z = z' := congrArg (fun b : B => b.1.val) he
    have hyy : y = y' := congrArg (fun b : B => b.2.val) he
    subst z'
    subst y'
    rfl
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card R by rw [hFar]; decide)).1
  obtain ⟨y₀, z₀, hy₀, hz₀, h₀⟩ := exists_graph_boundary_pair Γ hconn z.property
  let y : T := ⟨y₀, hy₀⟩
  let w : O y := ⟨⟨z₀, hz₀⟩, h₀⟩
  change Nat.card T = 12 at hTwo
  change Nat.card R = 3 at hFar
  let : Fintype T := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let : ∀ z : R, Fintype (Γ.neighborSet z.val) := fun _ => Fintype.ofFinite _
  let : Finite B := inferInstanceAs (Finite (Σ z : R, Γ.neighborSet z.val))
  have hA : Nat.card A = 12 * Nat.card (O y) := by
    rw [Nat.card_sigma]
    simp only [show ∀ u : T, Nat.card (O u) = Nat.card (O y) from fun u => hconst u y,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, hTwo]
    rfl
  have hB : Nat.card B = 12 := by
    rw [Nat.card_sigma]
    simp only [hdeg, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, hFar]
    rfl
  have hle := Nat.card_le_card_of_injective f hf
  have hpos : 0 < Nat.card (O y) := Nat.card_pos_iff.mpr ⟨⟨w⟩, inferInstance⟩
  have hone : Nat.card (O y) = 1 := by omega
  have hAB : Nat.card A = Nat.card B := by rw [hA, hB, hone]
  have hsurj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hAB⟩).2
  constructor
  · intro u
    let : Fintype (O u) := Fintype.ofFinite _
    have hcard : Fintype.card (O u) = 1 :=
      Nat.card_eq_fintype_card.symm.trans ((hconst u y).trans hone)
    obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hcard
    exact ⟨v.val, v.property, fun w hw => congrArg Subtype.val (hv ⟨w, hw⟩)⟩
  · intro w u hu
    obtain ⟨a, ha⟩ := hsurj ⟨w, ⟨u, hu⟩⟩
    have he : a.1.val = u := congrArg (fun b : B => b.2.val) ha
    exact he ▸ a.1.property

omit [Finite V] in
private theorem graphFar_pairwise (x : V)
    (hunique : ∀ y : {y // GraphDistanceTwo Γ x y},
      ∃! z : {z // GraphFar Γ x z}, Γ.Adj y.val z.val)
    (hbound : ∀ z : {z // GraphFar Γ x z}, ∀ y : V, Γ.Adj z.val y → GraphDistanceTwo Γ x y)
    {y z : V} (hy : GraphFar Γ x y) (hz : GraphFar Γ x z) (hne : y ≠ z) : GraphFar Γ y z := by
  refine ⟨hne, fun ha => hz.2.2 (hbound ⟨y, hy⟩ z ha).2.2, ?_⟩
  intro ⟨w, hyw, hzw⟩
  obtain ⟨u, _, hu⟩ := hunique ⟨w, hbound ⟨y, hy⟩ w hyw⟩
  have hey : (⟨y, hy⟩ : {v // GraphFar Γ x v}) = u := hu _ hyw.symm
  have hez : (⟨z, hz⟩ : {v // GraphFar Γ x v}) = u := hu _ hzw.symm
  exact hne (congrArg Subtype.val (hey.trans hez.symm))

variable {H : Type*} [Group H] [MulAction H V]

omit [Finite V] in
private theorem graphCommonNeighbor_smul_iff
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (g : H) (x y : V) : (∃ z, Γ.Adj (g • x) z ∧ Γ.Adj (g • y) z) ↔
      ∃ z, Γ.Adj x z ∧ Γ.Adj y z := by
  constructor
  · rintro ⟨z, hx, hy⟩
    refine ⟨g⁻¹ • z, (hact g x (g⁻¹ • z)).mp ?_, (hact g y (g⁻¹ • z)).mp ?_⟩
    · simpa only [smul_inv_smul] using hx
    · simpa only [smul_inv_smul] using hy
  · rintro ⟨z, hx, hy⟩
    exact ⟨g • z, (hact g x z).mpr hx, (hact g y z).mpr hy⟩

omit [Finite V] in
private theorem graphFar_smul_iff
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (g : H) (x y : V) : GraphFar Γ (g • x) (g • y) ↔ GraphFar Γ x y := by
  have heq : g • x = g • y ↔ x = y := (MulAction.toPerm g).injective.eq_iff
  simp only [GraphFar, ne_eq, heq, hact, graphCommonNeighbor_smul_iff Γ hact]

omit [Finite V] in
/-- The action of a graph automorphism preserves distance two. -/
theorem graphDistanceTwo_smul_iff
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (g : H) (x y : V) : GraphDistanceTwo Γ (g • x) (g • y) ↔ GraphDistanceTwo Γ x y := by
  have heq : g • x = g • y ↔ x = y := (MulAction.toPerm g).injective.eq_iff
  simp only [GraphDistanceTwo, ne_eq, heq, hact, graphCommonNeighbor_smul_iff Γ hact]

omit [Finite V] in
/-- The stabilizer of a base vertex preserves counts of far neighbors. -/
theorem graph_far_neighbor_card_eq_of_stabilizer
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    {x y y' : V} (g : H) (hx : g • x = x) (hy : g • y = y') :
    Nat.card {z : {z // GraphFar Γ x z} // Γ.Adj y z.val} =
      Nat.card {z : {z // GraphFar Γ x z} // Γ.Adj y' z.val} := by
  let e := (MulAction.toPerm g).subtypeEquiv fun z => by
    change GraphFar Γ x z ↔ GraphFar Γ x (g • z)
    simpa only [hx] using (graphFar_smul_iff Γ hact g x z).symm
  apply Nat.card_congr
  refine e.subtypeEquiv fun z => ?_
  change Γ.Adj y z.val ↔ Γ.Adj y' (g • z.val)
  rw [← hy, hact]

/-- A simple group of order 1440 cannot act transitively when these graph
layers produce five invariant blocks of size four. -/
theorem no_simple_order1440_of_twenty_graph_layers [Finite H] [IsSimpleGroup H]
    (hH : Nat.card H = 1440) (hV : Nat.card V = 20) (hconn : Γ.Connected)
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (htrans : ∀ x y : V, ∃ g : H, g • x = y)
    (hdeg : ∀ v : V, Nat.card (Γ.neighborSet v) = 4)
    (hTwo : ∀ x, Nat.card {y // GraphDistanceTwo Γ x y} = 12)
    (hFar : ∀ x, Nat.card {z // GraphFar Γ x z} = 3)
    (hconst : ∀ x (y y' : {y // GraphDistanceTwo Γ x y}),
      Nat.card {z : {z // GraphFar Γ x z} // Γ.Adj y.val z.val} =
        Nat.card {z : {z // GraphFar Γ x z} // Γ.Adj y'.val z.val}) : False := by
  classical
  have hp {x y z : V} (hy : GraphFar Γ x y) (hz : GraphFar Γ x z) (hne : y ≠ z) :
      GraphFar Γ y z := by
    obtain ⟨hu, hb⟩ := graph_far_boundary_of_twenty_layers Γ hconn x hdeg (hTwo x) (hFar x) (hconst x)
    exact graphFar_pairwise Γ x hu hb hy hz hne
  let s : Setoid V := {
    r := fun x y => x = y ∨ GraphFar Γ x y
    iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ graphFar_symm Γ),
      fun {a b c} h₁ h₂ => by
        rcases h₁ with rfl | h₁
        · exact h₂
        rcases h₂ with rfl | h₂
        · exact Or.inr h₁
        by_cases h : a = c
        · exact Or.inl h
        · exact Or.inr (hp (graphFar_symm Γ h₁) h₂ h)⟩ }
  let U := Quotient s
  let q : V → U := Quotient.mk s
  have hq : Function.Surjective q := Quotient.mk_surjective
  let : Finite U := Finite.of_surjective q hq
  let : Fintype U := Fintype.ofFinite _
  have hinv (g : H) {a b : V} (hab : s.r a b) : s.r (g • a) (g • b) := by
    rcases hab with rfl | hab
    · exact Or.inl rfl
    · exact Or.inr ((graphFar_smul_iff Γ hact g a b).mpr hab)
  let m (g : H) : U → U := Quotient.map (sa := s) (sb := s) (fun x : V => g • x) (fun _ _ h => hinv g h)
  let : MulAction H U := {
    smul := m
    one_smul := by
      intro u
      obtain ⟨x, rfl⟩ := hq u
      change q ((1 : H) • x) = q x
      rw [one_smul]
    mul_smul := by
      intro g h u
      obtain ⟨x, rfl⟩ := hq u
      change q ((g * h) • x) = q (g • h • x)
      rw [mul_smul] }
  have hfib (u : U) : Nat.card {x // q x = u} = 4 := by
    obtain ⟨a, rfl⟩ := hq u
    let F := {x // q x = q a}
    let b : F := ⟨a, rfl⟩
    let e : {x : F // x ≠ b} ≃ {x // GraphFar Γ a x} := {
      toFun := fun x => ⟨x.val.val, by
        have h : s.r x.val.val a := Quotient.exact x.val.property
        rcases h with he | hf
        · exact (x.property (Subtype.ext he)).elim
        · exact graphFar_symm Γ hf⟩
      invFun := fun x => ⟨⟨x.val, Quotient.sound (Or.inr (graphFar_symm Γ x.property))⟩,
        fun h => x.property.1 (congrArg Subtype.val h).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    change Nat.card F = 4
    rw [← Nat.card_congr (Equiv.optionSubtypeNe b), Finite.card_option, Nat.card_congr e, hFar]
  have hU : Nat.card U = 5 := by
    have hsum : Nat.card (Σ u : U, {x // q x = u}) = 4 * Nat.card U := by
      rw [Nat.card_sigma]
      simp only [hfib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      exact Nat.mul_comm _ _
    have he := Nat.card_congr (Equiv.sigmaFiberEquiv q)
    rw [hsum, hV] at he
    omega
  let ρ := MulAction.toPermHom H U
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hbot | htop
  · have hle := Nat.card_le_card_of_injective ρ ((MonoidHom.ker_eq_bot_iff ρ).mp hbot)
    rw [hH, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hU] at hle
    exact (by decide : ¬ 1440 ≤ (5 : ℕ).factorial) hle
  · have hsub : Subsingleton U := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := hq a
      obtain ⟨y, rfl⟩ := hq b
      obtain ⟨g, hg⟩ := htrans x y
      have hgk : g ∈ ρ.ker := by
        rw [htop]
        exact Subgroup.mem_top g
      have hfix := congrArg (fun f : Equiv.Perm U => f (q x)) (MonoidHom.mem_ker.mp hgk)
      change q (g • x) = q x at hfix
      exact hfix.symm.trans (congrArg q hg)⟩
    have hle := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega

/-- The last graph layer and boundary uniformity follow from the distance-two
layer size and transitivity of the vertex stabilizers on it. -/
theorem no_simple_order1440_of_twelve_distance_two_vertices [Finite H] [IsSimpleGroup H]
    (hH : Nat.card H = 1440) (hV : Nat.card V = 20) (hconn : Γ.Connected)
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (htrans : ∀ x y : V, ∃ g : H, g • x = y)
    (hdeg : ∀ v : V, Nat.card (Γ.neighborSet v) = 4)
    (hTwo : ∀ x, Nat.card {y // GraphDistanceTwo Γ x y} = 12)
    (hstab : ∀ x y y', GraphDistanceTwo Γ x y → GraphDistanceTwo Γ x y' →
      ∃ g : H, g • x = x ∧ g • y = y') : False := by
  refine no_simple_order1440_of_twenty_graph_layers Γ hH hV hconn hact htrans hdeg hTwo
    (fun x => graph_far_card_three Γ x hV (hdeg x) (hTwo x)) ?_
  intro x y y'
  obtain ⟨g, hx, hy⟩ := hstab x y.val y'.val y.property y'.property
  exact graph_far_neighbor_card_eq_of_stabilizer Γ hact g hx hy

end Erdos1160
