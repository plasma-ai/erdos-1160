module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

meta import Lean.Elab.Tactic.Omega

/-!
# Connectedness of the order-1440 graph

Every component contains a vertex and its four neighbors. The transitive
component action of a simple group of order 1440 forces a single component.
-/

@[expose] public section

namespace Erdos1160

/-- A four-regular graph on twenty vertices with the stated transitive simple
group action is connected. -/
theorem connected_of_order1440_transitive_four_regular_graph
    {V H : Type*} [Finite V] [Group H] [Finite H] [IsSimpleGroup H] [MulAction H V]
    (Γ : SimpleGraph V) (hH : Nat.card H = 1440) (hV : Nat.card V = 20)
    (hact : ∀ (g : H) (x y : V), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (htrans : ∀ x y : V, ∃ g : H, g • x = y)
    (hdeg : ∀ x : V, Nat.card (Γ.neighborSet x) = 4) : Γ.Connected := by
  classical
  let s := Γ.reachableSetoid
  let U := Quotient s
  let q : V → U := Quotient.mk s
  have hq : Function.Surjective q := Quotient.mk_surjective
  let : Finite U := Finite.of_surjective q hq
  let : Fintype U := Fintype.ofFinite _
  have hinv (g : H) {x y : V} (h : s.r x y) : s.r (g • x) (g • y) := by
    let f : SimpleGraph.Hom Γ Γ := ⟨fun x => g • x, by
      intro x y hxy
      exact (hact g x y).mpr hxy⟩
    exact SimpleGraph.Reachable.map f h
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
  have hfib (u : U) : 5 ≤ Nat.card {x // q x = u} := by
    obtain ⟨a, rfl⟩ := hq u
    let F := {x // q x = q a}
    let b : F := ⟨a, rfl⟩
    let f (x : Γ.neighborSet a) : {y : F // y ≠ b} := by
      have ha : Γ.Adj a x.val := x.property
      refine ⟨⟨x.val, Quotient.sound ha.symm.reachable⟩, fun h => ?_⟩
      have he : x.val = a := congrArg Subtype.val h
      rw [he] at ha
      exact Γ.irrefl ha
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun y => y.val.val) h)
    have hle := Nat.card_le_card_of_injective f hf
    rw [hdeg] at hle
    change 5 ≤ Nat.card F
    rw [← Nat.card_congr (Equiv.optionSubtypeNe b), Finite.card_option]
    omega
  have hU : Nat.card U ≤ 4 := by
    have hsum : 5 * Nat.card U ≤ 20 := calc
      _ = ∑ _ : U, 5 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
        exact Nat.mul_comm _ _
      _ ≤ ∑ u : U, Nat.card {x // q x = u} := Finset.sum_le_sum fun u _ => hfib u
      _ = Nat.card V := by rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv q)]
      _ = 20 := hV
    omega
  let ρ := MulAction.toPermHom H U
  have hker : ρ.ker = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_left fun hbot => by
    have hle := Nat.card_le_card_of_injective ρ ((MonoidHom.ker_eq_bot_iff ρ).mp hbot)
    rw [hH, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card] at hle
    exact (by decide : ¬ 1440 ≤ (4 : ℕ).factorial) (hle.trans (Nat.factorial_le hU))
  have hVpos : 0 < Nat.card V := by rw [hV]; decide
  let : Nonempty V := (Nat.card_pos_iff.mp hVpos).1
  refine ⟨fun x y => (show s.r x y from Quotient.exact (s := s) ?_)⟩
  obtain ⟨g, hg⟩ := htrans x y
  have hgk : g ∈ ρ.ker := by
    rw [hker]
    exact Subgroup.mem_top g
  have hfix := congrArg (fun f : Equiv.Perm U => f (q x)) (MonoidHom.mem_ker.mp hgk)
  change q (g • x) = q x at hfix
  exact hfix.symm.trans (congrArg q hg)

end Erdos1160
