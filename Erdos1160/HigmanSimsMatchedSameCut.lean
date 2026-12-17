module

public import Erdos1160.HigmanSimsStoredChartWeightAttachment

/-!
# A matched pair at the same cut in a higher degree
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- Matching at an explicit cut allows different degrees to use the same
ambient quotients. -/
abbrev simsWeightMatchedAtCut {i c : ℕ}
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c) : Subgroup (G × H) :=
  simsMatchedPairs (simsWeightSubgroup G i) (simsWeightSubgroup H i)
    (simsWeightProjection G c) (simsWeightProjection H c) e

private theorem simsWeightStripTruncate_sameCut_val (G : Type*) [Group G] {i j c : ℕ}
    (hij : i ≤ j) (a : simsWeightStrip G j c) :
    (simsWeightStripTruncate G hij (le_rfl : c ≤ c) a : G ⧸ simsWeightSubgroup G c) = a.val := by
  obtain ⟨g, _, he⟩ := mem_map.mp a.property
  change simsWeightCutMap G (le_rfl : c ≤ c) (a : G ⧸ simsWeightSubgroup G c) = _
  rw [← he, simsWeightCutMap_projection]

/-- Under the compatible comparisons at one cut, membership of the first
coordinate in the higher weight determines membership of both coordinates
and the corresponding matched pair. -/
theorem simsWeightMatchedAtCut_mem_of_first_mem {i j c : ℕ} (hij : i ≤ j) (hjc : j ≤ c)
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (E : simsWeightStrip G j c ≃* simsWeightStrip H j c)
    (h : e.toMonoidHom.comp (simsWeightStripTruncate G hij (le_rfl : c ≤ c)) =
      (simsWeightStripTruncate H hij (le_rfl : c ≤ c)).comp E.toMonoidHom)
    {z : G × H} (hz : z ∈ simsWeightMatchedAtCut e) (hz₀ : z.1 ∈ simsWeightSubgroup G j) :
    z ∈ simsWeightMatchedAtCut E := by
  obtain ⟨_, a, ha₀, ha₁⟩ := mem_simsMatchedPairs.mp hz
  let b : simsWeightStrip G j c :=
    ⟨simsWeightProjection G c z.1, mem_map_of_mem _ hz₀⟩
  have hba : simsWeightStripTruncate G hij (le_rfl : c ≤ c) b = a := by
    apply Subtype.ext
    rw [simsWeightStripTruncate_sameCut_val]
    exact ha₀.symm
  have hb₁ : (E b : H ⧸ simsWeightSubgroup H c) = simsWeightProjection H c z.2 := by
    have hh := congrArg Subtype.val (DFunLike.congr_fun h b)
    change (e (simsWeightStripTruncate G hij (le_rfl : c ≤ c) b) : H ⧸ simsWeightSubgroup H c) =
      (simsWeightStripTruncate H hij (le_rfl : c ≤ c) (E b) : H ⧸ simsWeightSubgroup H c) at hh
    rw [hba, simsWeightStripTruncate_sameCut_val, ha₁] at hh
    exact hh.symm
  obtain ⟨v, hv, he⟩ := mem_map.mp (E b).property
  have hproj := congrArg (simsWeightCutMap H hjc) (he.trans hb₁)
  rw [simsWeightCutMap_projection, simsWeightCutMap_projection] at hproj
  have hvone : simsWeightProjection H j v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
  have hz₁ : z.2 ∈ simsWeightSubgroup H j :=
    (QuotientGroup.eq_one_iff z.2).mp (hproj.symm.trans hvone)
  exact mem_simsMatchedPairs.mpr ⟨⟨hz₀, hz₁⟩, b, rfl, hb₁⟩

/-- First-coordinate projection to the actual weight subgroup of one
matched strip. -/
def simsWeightMatchedAtCut_first {i c : ℕ}
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c) :
    simsWeightMatchedAtCut e →* simsWeightSubgroup G i :=
  ((MonoidHom.fst G H).comp (simsWeightMatchedAtCut e).subtype).codRestrict _
    fun z => (mem_simsMatchedPairs.mp z.property).1.1

theorem simsWeightMatchedAtCut_first_surjective {i c : ℕ}
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c) :
    Function.Surjective (simsWeightMatchedAtCut_first e) := by
  intro a
  obtain ⟨b, hb⟩ := simsWeightStripMap_surjective H i c (e (simsWeightStripMap G i c a))
  let z : G × H := ((a : G), (b : H))
  have hz : z ∈ simsWeightMatchedAtCut e := mem_simsMatchedPairs.mpr
    ⟨⟨a.property, b.property⟩, simsWeightStripMap G i c a, rfl,
      congrArg Subtype.val hb.symm⟩
  exact ⟨⟨z, hz⟩, rfl⟩

/-- In particular, the kernel of the first projection modulo the third
weight of a strong second strip lies in the matched third strip. -/
theorem simsWeightMatchedAtCut_secondKer_le_third {c : ℕ} (hc : 3 ≤ c)
    (e : simsWeightStrip G 2 c ≃* simsWeightStrip H 2 c)
    (E : simsWeightStrip G 3 c ≃* simsWeightStrip H 3 c)
    (h : e.toMonoidHom.comp (simsWeightStripTruncate G (show 2 ≤ 3 from by decide) (le_rfl : c ≤ c)) =
      (simsWeightStripTruncate H (show 2 ≤ 3 from by decide) (le_rfl : c ≤ c)).comp E.toMonoidHom) :
    ((simsWeightStripMap G 2 3).comp (simsWeightMatchedAtCut_first e)).ker.map
      (simsWeightMatchedAtCut e).subtype ≤ simsWeightMatchedAtCut E := by
  rintro _ ⟨z, hz, rfl⟩
  have he : simsWeightStripMap G 2 3 (simsWeightMatchedAtCut_first e z) = 1 :=
    MonoidHom.mem_ker.mp hz
  have hfst : (z : G × H).1 ∈ simsWeightSubgroup G 3 :=
    (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val he)
  exact simsWeightMatchedAtCut_mem_of_first_mem (by decide) hc e E h z.property hfst

end Erdos1160.Higman
