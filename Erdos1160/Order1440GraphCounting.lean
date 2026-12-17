module

public import Erdos1160.Order1440GraphLocal

import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

meta import Lean.Elab.Tactic.Omega

/-!
# The twelve vertices at distance two

Counting ordered two-edge walks counts twelve incidences. Local transitivity
makes the number of common neighbors constant, and the order-three action
rules out the three cases in which that number exceeds one.
-/

@[expose] public section

namespace Erdos1160

variable {V H : Type*} [Finite V] [Group H] [MulAction H V] (Γ : SimpleGraph V)

private theorem graph_count_two_common_neighbor_pairs
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (hlocal : GraphLocalTwoTransitive (H := H) Γ)
    (x : V) (hdeg : Nat.card (Γ.neighborSet x) = 4)
    (hT : Nat.card {y // GraphDistanceTwo Γ x y} = 6)
    (hC : ∀ y : {y // GraphDistanceTwo Γ x y},
      Nat.card {a : Γ.neighborSet x // Γ.Adj y.val a.val} = 2)
    (g : H) (hx : g • x = x) (hg : ∀ y : V, g • y = y ↔ y = x ∨ Γ.Adj x y) : False := by
  classical
  let N := Γ.neighborSet x
  let T := {y // GraphDistanceTwo Γ x y}
  let : Fintype N := Fintype.ofFinite _
  let P := ((Finset.univ : Finset N).powersetCard 2)
  let A (y : T) := (Finset.univ : Finset N).filter fun a => Γ.Adj y.val a.val
  have hA (y : T) : (A y).card = 2 := by
    let e : (A y : Type _) ≃ {a : N // Γ.Adj y.val a.val} :=
      Equiv.subtypeEquivRight fun a => by simp [A]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, hC]
  let f (y : T) : P := ⟨A y, Finset.mem_powersetCard_univ.mpr (hA y)⟩
  have hP : Nat.card (P : Type _) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    change ((Finset.univ : Finset N).powersetCard 2).card = 6
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_eq_nat_card, hdeg]
    decide
  obtain ⟨y₀⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card T by rw [hT]; decide)).1
  obtain ⟨a, b, hab, habA⟩ := Finset.card_eq_two.mp (hA y₀)
  have haA : a ∈ A y₀ := by rw [habA]; simp
  have hbA : b ∈ A y₀ := by rw [habA]; simp
  have ha : Γ.Adj y₀.val a.val := (Finset.mem_filter.mp haA).2
  have hb : Γ.Adj y₀.val b.val := (Finset.mem_filter.mp hbA).2
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨c, d, hcd, hp⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard_univ.mp p.property)
    obtain ⟨k, hk, hka, hkb⟩ := hlocal x a b c d hab hcd
    have hy : GraphDistanceTwo Γ x (k • y₀.val) := by
      simpa only [hk] using (graphDistanceTwo_smul_iff Γ hact k x y₀.val).mpr y₀.property
    let y : T := ⟨k • y₀.val, hy⟩
    have hc : c ∈ A y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change Γ.Adj (k • y₀.val) c.val
      rw [← hka, hact]
      exact ha⟩
    have hd : d ∈ A y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change Γ.Adj (k • y₀.val) d.val
      rw [← hkb, hact]
      exact hb⟩
    have hsub : p.val ⊆ A y := by
      rw [hp]
      exact Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩
    exact ⟨y, Subtype.ext ((Finset.eq_of_subset_of_card_le hsub (by
      rw [hA y, Finset.mem_powersetCard_univ.mp p.property])).symm)⟩
  have hcard : Nat.card T = Nat.card (P : Type _) := hT.trans hP.symm
  have hf := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hs, hcard⟩).1
  have hgy : GraphDistanceTwo Γ x (g • y₀.val) := by
    simpa only [hx] using (graphDistanceTwo_smul_iff Γ hact g x y₀.val).mpr y₀.property
  let y₁ : T := ⟨g • y₀.val, hgy⟩
  have he : f y₁ = f y₀ := by
    apply Subtype.ext
    change A y₁ = A y₀
    ext a'
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    change Γ.Adj (g • y₀.val) a'.val ↔ Γ.Adj y₀.val a'.val
    have ha' : g • a'.val = a'.val := (hg a'.val).mpr (Or.inr a'.property)
    simpa only [ha'] using hact g y₀.val a'.val
  have hfixed : g • y₀.val = y₀.val := congrArg Subtype.val (hf he)
  exact ((hg y₀.val).mp hfixed).elim (fun h => y₀.property.1 h.symm) y₀.property.2.1

/-- The local graph properties force twelve vertices at distance two from
each base vertex. -/
theorem graph_distance_two_card_twelve (hV : Nat.card V = 20) (hconn : Γ.Connected)
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (hdeg : ∀ v : V, Nat.card (Γ.neighborSet v) = 4)
    (htri : ∀ x y z : V, Γ.Adj x y → Γ.Adj x z → ¬ Γ.Adj y z)
    (hlocal : GraphLocalTwoTransitive (H := H) Γ)
    (x : V) (g : H) (hg : g ^ 3 = 1)
    (hfix : ∀ y : V, g • y = y ↔ y = x ∨ Γ.Adj x y) :
    Nat.card {y // GraphDistanceTwo Γ x y} = 12 := by
  classical
  let N := Γ.neighborSet x
  let T := {y // GraphDistanceTwo Γ x y}
  let C (y : T) := {a : N // Γ.Adj y.val a.val}
  let F (a : N) := {y : Γ.neighborSet a.val // y.val ≠ x}
  let L := Σ y : T, C y
  let R := Σ a : N, F a
  let e : L ≃ R := {
    toFun := fun t => ⟨t.2.val, ⟨⟨t.1.val, t.2.property.symm⟩, t.1.property.1.symm⟩⟩
    invFun := fun t => ⟨⟨t.2.val.val, t.2.property.symm, fun h =>
      htri x t.1.val t.2.val.val t.1.property h t.2.val.property,
      ⟨t.1.val, t.1.property, t.2.val.property.symm⟩⟩, ⟨t.1, t.2.val.property.symm⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hF (a : N) : Nat.card (F a) = 3 := by
    let v : Γ.neighborSet a.val := ⟨x, a.property.symm⟩
    let f : F a ≃ {w : Γ.neighborSet a.val // w ≠ v} :=
      Equiv.subtypeEquivRight fun w => not_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
    have hc := Nat.card_congr (Equiv.optionSubtypeNe v)
    rw [Finite.card_option, hdeg] at hc
    rw [Nat.card_congr f]
    omega
  let : Fintype N := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  have hR : Nat.card R = 12 := by
    rw [Nat.card_sigma]
    simp only [hF, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
    have hN : Nat.card N = 4 := hdeg x
    rw [hN]
    rfl
  have hL : Nat.card L = 12 := (Nat.card_congr e).trans hR
  obtain ⟨t⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card L by rw [hL]; decide)).1
  have hCconst (y : T) : Nat.card (C y) = Nat.card (C t.1) := by
    obtain ⟨k, hk, hy⟩ := graph_distance_two_transitive_of_local_two_transitive Γ hact
      (fun z => by rw [hdeg]; decide) hlocal y.property t.1.property
    let f := (MulAction.toPerm k).subtypeEquiv fun a => by
      change Γ.Adj x a ↔ Γ.Adj x (k • a)
      simpa only [hk] using (hact k x a).symm
    apply Nat.card_congr
    refine f.subtypeEquiv fun a => ?_
    change Γ.Adj y.val a.val ↔ Γ.Adj t.1.val (k • a.val)
    simpa only [hy] using (hact k y.val a.val).symm
  have hmul : Nat.card T * Nat.card (C t.1) = 12 := by
    rw [Nat.card_sigma, Finset.sum_congr rfl (fun y _ => hCconst y),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card] at hL
    exact hL
  have hCpos : 0 < Nat.card (C t.1) := Nat.card_pos_iff.mpr ⟨⟨t.2⟩, inferInstance⟩
  have hCle := Nat.card_le_card_of_injective (fun a : C t.1 => a.val) Subtype.val_injective
  change Nat.card (C t.1) ≤ Nat.card (Γ.neighborSet x) at hCle
  rw [hdeg] at hCle
  have hdvd := three_dvd_card_graph_distance_two Γ hact x g hg hfix
  change 3 ∣ Nat.card T at hdvd
  have hcases : Nat.card (C t.1) = 1 ∨ Nat.card (C t.1) = 2 ∨
      Nat.card (C t.1) = 3 ∨ Nat.card (C t.1) = 4 := by omega
  rcases hcases with hc | hc | hc | hc
  · rw [hc, mul_one] at hmul
    exact hmul
  · rw [hc] at hmul
    have hT : Nat.card T = 6 := by omega
    exact (graph_count_two_common_neighbor_pairs Γ hact hlocal x (hdeg x)
      hT (fun y => (hCconst y).trans hc) g ((hfix x).mpr (Or.inl rfl)) hfix).elim
  · rw [hc] at hmul
    omega
  · rw [hc] at hmul
    have hT : Nat.card T = 3 := by omega
    have hz : Nat.card {z // GraphFar Γ x z} = 12 := by
      have heq := graph_layer_card Γ x
      rw [hV, hdeg x, show Nat.card {y // GraphDistanceTwo Γ x y} = 3 from hT] at heq
      omega
    obtain ⟨z⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {z // GraphFar Γ x z} by rw [hz]; decide)).1
    obtain ⟨y, w, hy, hw, hyw⟩ := exists_graph_boundary_pair Γ hconn z.property
    let a : T := ⟨y, hy⟩
    let f : C a → Γ.neighborSet y := fun b => ⟨b.val.val, b.property⟩
    have hf : Function.Injective f := fun b b' h =>
      Subtype.ext (Subtype.ext (congrArg (fun v : Γ.neighborSet y => v.val) h))
    have hc4 := (hCconst a).trans hc
    have heq : Nat.card (C a) = Nat.card (Γ.neighborSet y) := hc4.trans (hdeg y).symm
    have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, heq⟩).2
    obtain ⟨b, hb⟩ := hs ⟨w, hyw⟩
    have hbw : b.val.val = w := congrArg Subtype.val hb
    have hxb : Γ.Adj x b.val.val := b.val.property
    exact (hw.2.1 (hbw ▸ hxb)).elim

/-- The local graph and fixed-point data exclude a transitive action of a
simple order-1440 group on the twenty vertices. -/
theorem no_simple_order1440_of_local_graph [Finite H] [IsSimpleGroup H]
    (hH : Nat.card H = 1440) (hV : Nat.card V = 20) (hconn : Γ.Connected)
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (htrans : ∀ x y : V, ∃ g : H, g • x = y)
    (hdeg : ∀ v : V, Nat.card (Γ.neighborSet v) = 4)
    (htri : ∀ x y z : V, Γ.Adj x y → Γ.Adj x z → ¬ Γ.Adj y z)
    (hlocal : GraphLocalTwoTransitive (H := H) Γ)
    (hfix : ∀ x : V, ∃ g : H, g ^ 3 = 1 ∧ ∀ y : V, g • y = y ↔ y = x ∨ Γ.Adj x y) :
    False := by
  refine no_simple_order1440_of_twelve_distance_two_vertices Γ hH hV hconn hact htrans hdeg ?_ ?_
  · intro x
    obtain ⟨g, hg, h⟩ := hfix x
    exact graph_distance_two_card_twelve Γ hV hconn hact hdeg htri hlocal x g hg h
  · intro x y y' hy hy'
    exact graph_distance_two_transitive_of_local_two_transitive Γ hact
      (fun z => by rw [hdeg]; decide) hlocal hy hy'

end Erdos1160
