module

public import Erdos1160.HigmanSimsStoredChartWeightAttachment
public import Erdos1160.PrimeRelativeNormalForm

/-!
# Marked kernel of the next weight cut
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

/-- Include a projected cutoff-layer element in the truncation kernel. -/
def simsWeightStripNextKernelLift (G : Type*) [Group G]
    {i c : ℕ} (hic : i ≤ c) : simsWeightStrip G c (c + 1) →*
      (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c)).ker :=
  (Subgroup.inclusion (Subgroup.map_mono (simsWeightSubgroup_antitone hic) :
    simsWeightStrip G c (c + 1) ≤ simsWeightStrip G i (c + 1))).codRestrict _ fun z => by
      obtain ⟨g, hg, he⟩ := mem_map.mp z.property
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      change simsWeightCutMap G (Nat.le_succ c) (z : G ⧸ simsWeightSubgroup G (c + 1)) = 1
      rw [← he, simsWeightCutMap_projection]
      exact (QuotientGroup.eq_one_iff g).mpr hg

/-- The next-cut kernel is the projected weight-`c` layer, with the same
ambient representative for each mark. -/
noncomputable def simsWeightStripNextKernelEquiv (G : Type*) [Group G]
    {i c : ℕ} (hic : i ≤ c) : simsWeightStrip G c (c + 1) ≃*
      (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c)).ker :=
  MulEquiv.ofBijective (simsWeightStripNextKernelLift G hic) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact congrArg
        (fun z : (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c)).ker =>
          ((z : simsWeightStrip G i (c + 1)) : G ⧸ simsWeightSubgroup G (c + 1))) h
    · intro a
      obtain ⟨g, _, he⟩ := mem_map.mp a.val.property
      have hkill : simsWeightProjection G c g = 1 := by
        have h := congrArg Subtype.val (MonoidHom.mem_ker.mp a.property)
        change simsWeightCutMap G (Nat.le_succ c)
          (a.val : G ⧸ simsWeightSubgroup G (c + 1)) = 1 at h
        rwa [← he, simsWeightCutMap_projection] at h
      have hg : g ∈ simsWeightSubgroup G c := (QuotientGroup.eq_one_iff g).mp hkill
      refine ⟨⟨simsWeightProjection G (c + 1) g, mem_map_of_mem _ hg⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact he)

@[simp]
theorem simsWeightStripNextKernelEquiv_val (G : Type*) [Group G]
    {i c : ℕ} (hic : i ≤ c) (z : simsWeightStrip G c (c + 1)) :
    ((simsWeightStripNextKernelEquiv G hic z : simsWeightStrip G i (c + 1)) :
      G ⧸ simsWeightSubgroup G (c + 1)) = z.val := rfl

/-- The sorted marks and ordered digits of the projected layer give ordered
digits on the next-cut kernel with the same radices. -/
theorem exists_simsWeightStripNextKernelRelativeNormalForm (G : Type*) [Group G]
    {i c m : ℕ} (hic : i ≤ c) (x : Fin m → simsWeightSubgroup G c) (r : Fin m → ℕ)
    (e : ((j : Fin m) → Fin (r j)) ≃ simsWeightStrip G c (c + 1))
    (he : ∀ d, e d = relativePrefixWord (simsWeightStripMap G c (c + 1) ∘ x) r le_rfl d) :
    ∃ E : ((j : Fin m) → Fin (r j)) ≃
        (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c)).ker,
      ∀ d, E d = relativePrefixWord
        (fun j => simsWeightStripNextKernelEquiv G hic (simsWeightStripMap G c (c + 1) (x j)))
        r le_rfl d := by
  let lift := simsWeightStripNextKernelEquiv G hic
  refine ⟨e.trans lift.toEquiv, fun d => ?_⟩
  change lift (e d) = _
  rw [he]
  exact map_relativePrefixWord lift.toMonoidHom _ r le_rfl d

end Erdos1160.Higman
