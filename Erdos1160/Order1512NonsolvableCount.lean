module

public import Erdos1160.Order1512SolvableNormalCount

import Erdos1160.Order1512MoverModels
import Erdos1160.Order1512PairNormalizer

/-!
# The nonsolvable group count at order 1512
-/

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

private def Order1512RadicalFree (G : FiniteGrp.{0}) : Prop :=
  ¬ Group.IsSolvable G ∧ ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥

private theorem gWith_order1512_radical_free_le :
    gWith Order1512RadicalFree 1512 ≤ 44998172352000 := by
  let T (j : Fin 4) := {s : Perm Order1512Points //
    s none = some (order1512ChartMarkedBlock (order1512MoverChart j), 0) ∧
      s (some (order1512ChartMarkedBlock (order1512MoverChart j), 0)) = none ∧
      s ∈ normalizer (zpowers (order1512ChartThree (order1512MoverChart j)) :
        Set (Perm Order1512Points))}
  let model (x : Σ j : Fin 4, T j) := cls (FiniteGrp.of
    (↥(order1512ChartStabilizer (order1512MoverChart x.1) ⊔
      zpowers ((x.2 : Perm Order1512Points) * (order1512MoverCorrection x.1)⁻¹))))
  have hcover : classesWith Order1512RadicalFree 1512 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hn, hrad⟩, rfl⟩
    obtain ⟨j, s, h₁, h₂, hnorm, ⟨e⟩⟩ := exists_order1512_mover_model G hG hn hrad
    exact ⟨⟨j, s, h₁, h₂, hnorm⟩, ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
  let B : Fin 4 → ℕ := ![10285296537600, 10285296537600, 14142282739200, 10285296537600]
  have hB (j : Fin 4) : Nat.card (T j) ≤ B j := by
    let c := order1512MoverChart j
    have h := card_order1512_marked_transporters_le (order1512ChartThree c)
      (order1512ChartThree_order c) (by simp : (none : Order1512Points) ≠ some (order1512ChartMarkedBlock c, 0))
      (order1512ChartThree_none c) (order1512ChartThree_marked c)
      (order1512ChartThree_fixedPoints c) (order1512ChartThree_cycleType c)
    refine h.trans_eq ?_
    have hc : ∀ k : Fin 4, 2 * (order1512ChartFixedCount (order1512MoverChart k) - 2).factorial *
        3 ^ order1512ChartCycleCount (order1512MoverChart k) *
        (order1512ChartCycleCount (order1512MoverChart k)).factorial = B k := by decide +kernel
    exact hc j
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Σ j : Fin 4, T j) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := model))
    _ = ∑ j : Fin 4, Nat.card (T j) := Nat.card_sigma
    _ ≤ ∑ j : Fin 4, B j := Finset.sum_le_sum fun j _ => hB j
    _ = _ := by decide +kernel

/-- The nonsolvable isomorphism classes at order 1512 fit the finite count. -/
theorem gWith_order1512_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 1512 ≤ 44998363226880 := by
  classical
  let A := classesWith Order1512RadicalFree 1512
  let B := classesWith (fun G => ¬ Group.IsSolvable G ∧
    ∃ K : Subgroup G, K.Normal ∧ Group.IsSolvable K ∧ K ≠ ⊥) 1512
  have hcover : classesWith (fun G => ¬ Group.IsSolvable G) 1512 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hn⟩, rfl⟩
    by_cases hr : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥
    · exact Or.inl ⟨G, ⟨hG, hn, hr⟩, rfl⟩
    · have hw : ∃ K : Subgroup G, K.Normal ∧ Group.IsSolvable K ∧ K ≠ ⊥ := by
        by_contra h
        apply hr
        intro K hN hs
        by_contra hne
        exact h ⟨K, hN, hs, hne⟩
      exact Or.inr ⟨G, ⟨hG, hn, hw⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 44998172352000 + 190874880 :=
      Nat.add_le_add gWith_order1512_radical_free_le gWith_solvable_normal_witness_1512_le
    _ = _ := by decide

end Erdos1160

/-- info: 'Erdos1160.gWith_order1512_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1512_nonsolvable_le
