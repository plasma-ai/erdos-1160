module

public import Erdos1160.HigmanSimsMatchedPairProjection
public import Erdos1160.HigmanSimsWeightedBracketCorrection

/-!
# Surjectivity and centrality for truncation of an actual strip
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

/-- Every projected generator or product lifts under truncation at fixed weight. -/
theorem simsWeightStripTruncate_self_surjective (G : Type*) [Group G]
    {i c d : ℕ} (hcd : c ≤ d) :
    Function.Surjective (simsWeightStripTruncate G (i := i) (j := i) le_rfl hcd) := by
  intro a
  obtain ⟨g, hg, he⟩ := mem_map.mp a.property
  refine ⟨⟨simsWeightProjection G d g, mem_map_of_mem _ hg⟩, ?_⟩
  apply Subtype.ext
  change simsWeightCutMap G hcd (simsWeightProjection G d g) = (a : G ⧸ simsWeightSubgroup G c)
  rw [simsWeightCutMap_projection]
  exact he

/-- When truncation removes one layer, its kernel is central in the higher strip. -/
theorem simsWeightStripTruncate_next_ker_le_center (G : Type*) [Group G]
    {i c : ℕ} (hc : 0 < c) :
    (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c)).ker ≤
      center (simsWeightStrip G i (c + 1)) := by
  intro a ha
  obtain ⟨g, _, he⟩ := mem_map.mp a.property
  have hkill : simsWeightProjection G c g = 1 := by
    have h := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    change simsWeightCutMap G (Nat.le_succ c) (a : G ⧸ simsWeightSubgroup G (c + 1)) = 1 at h
    rwa [← he, simsWeightCutMap_projection] at h
  have hz : (a : G ⧸ simsWeightSubgroup G (c + 1)) ∈
      center (G ⧸ simsWeightSubgroup G (c + 1)) := by
    rw [← he]
    exact simsWeightProjection_mem_center hc ((QuotientGroup.eq_one_iff g).mp hkill)
  apply mem_center_iff.mpr
  intro b
  apply Subtype.ext
  exact mem_center_iff.mp hz (b : G ⧸ simsWeightSubgroup G (c + 1))

end Erdos1160.Higman
