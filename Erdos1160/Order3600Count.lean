module

public import Erdos1160.Order3600RadicalFree
public import Erdos1160.Order3600SolvableRadicalCount

/-!
# The group count at order 3600
-/

public section

namespace Erdos1160

/-- The radical-free product contributes at most one isomorphism class. -/
theorem gWith_order3600_radical_free_le_one : gWith (fun G => solvableRadical G = ⊥) 3600 ≤ 1 := by
  let A := FiniteGrp.of (Fin 2 → alternatingGroup (Fin 5))
  have hs : classesWith (fun G => solvableRadical G = ⊥) 3600 ⊆ {cls A} := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff G A).mpr (order3600_radical_free_model G hG hR))
  exact (Set.ncard_le_ncard hs (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The groups with nontrivial solvable radical and the radical-free
product together bound the unrestricted count at order 3600. -/
theorem g_order3600_le : g 3600 ≤ 290451042213429 := by
  classical
  let A (G : FiniteGrp.{0}) := solvableRadical G ≠ ⊥
  let B (G : FiniteGrp.{0}) := solvableRadical G = ⊥
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 3600} ⊆
      classesWith A 3600 ∪ classesWith B 3600 := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hR : solvableRadical G = ⊥
    · exact Or.inr ⟨G, ⟨hG, hR⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, hR⟩, rfl⟩
  calc
    _ ≤ (classesWith A 3600 ∪ classesWith B 3600).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite A 3600).union (classesWith_finite B 3600))
    _ ≤ gWith A 3600 + gWith B 3600 := Set.ncard_union_le _ _
    _ ≤ 290451042213429 :=
      Nat.add_le_add gWith_order3600_nontrivial_solvable_radical_le gWith_order3600_radical_free_le_one

theorem gWith_order3600_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3600 ≤ 290451042213429 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 3600)).trans g_order3600_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order3600_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3600_nonsolvable_le
