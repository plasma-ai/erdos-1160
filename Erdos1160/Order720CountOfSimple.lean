module

public import Erdos1160.Order720SimpleNormal
public import Erdos1160.Order720SolvableNormalCount
public import Erdos1160.Order720SylowChart

import Mathlib.GroupTheory.Nilpotent

/-!
# The order-720 count from the simple family
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem gWith_order720_symmetric_six_le :
    gWith (fun G : FiniteGrp.{0} => Nonempty (G ≃* Perm (Fin 6))) 720 ≤ 1 := by
  classical
  let K := FiniteGrp.of (Perm (Fin 6))
  have hcover : classesWith (fun G : FiniteGrp.{0} => Nonempty (G ≃* Perm (Fin 6))) 720 ⊆ {cls K} := by
    rintro _ ⟨G, ⟨_, h⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff G K).mpr h)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The order-720 count reduces to the simple groups, after counting all
groups with a solvable normal subgroup or a simple subgroup of index two. -/
theorem g_order720_le_of_simple_cap (B : ℕ)
    (hS : gWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 720 ≤ B) :
    g 720 ≤ 773277777 + B := by
  let A := classesWith (fun G : FiniteGrp.{0} =>
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) 720
  let C := classesWith (fun G : FiniteGrp.{0} => Nonempty (G ≃* Perm (Fin 6))) 720
  let D := classesWith HasOrder720DegreeTenChart 720
  let E := classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 720
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 720} ⊆ ((A ∪ C) ∪ D) ∪ E := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N
    · exact Or.inl (Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
      by_contra hN
      exact h ⟨N, hn, hN, hs⟩
    rcases order720_radical_free_cases hG hrad with h | h | ⟨N, hn, hN⟩
    · exact Or.inl (Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
    let : N.Normal := hn
    let : IsSimpleGroup N := order720_normal_360_isSimpleGroup hrad N hN
    rcases order720_normal_simple_360_cases G hG N hN with ⟨T, ht, hT⟩ | h
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Group.IsNilpotent T := (IsPGroup.of_card (p := 2) (n := 1) hT).isNilpotent
      have hb := hrad T ht inferInstance
      rw [hb, Subgroup.card_bot] at hT
      contradiction
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  calc
    _ ≤ (((A ∪ C) ∪ D) ∪ E).ncard := Set.ncard_le_ncard hcover
      ((((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)).union
        (classesWith_finite _ _))
    _ ≤ A.ncard + C.ncard + D.ncard + E.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
    _ ≤ 773277777 + B := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add gWith_order720_nontrivial_solvable_normal_le
        gWith_order720_symmetric_six_le) gWith_order720_degree_ten_chart_le) hS

end Erdos1160

/-- info: 'Erdos1160.g_order720_le_of_simple_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order720_le_of_simple_cap
