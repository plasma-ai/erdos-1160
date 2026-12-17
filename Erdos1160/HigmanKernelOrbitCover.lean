module

public import Erdos1160.HigmanInvariantKernelCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A source coordinate change carrying the kernel of one spanning family to
the kernel of another induces an isomorphism of the corresponding groups. -/
theorem nonempty_mulEquiv_of_quadratic_kernel_map_eq {d k : ℕ}
    {b c : Idx d → Fin k → ZMod 2} (hb : Spans b) (hc : Spans c)
    (A : AddAut (Fin d → ZMod 2))
    (h : (coefficientLinearMap b).ker.map (quadraticCoordinateEquiv A).toLinearMap =
      (coefficientLinearMap c).ker) :
    Nonempty (HG b ≃* HG c) := by
  let U := quadraticCoordinateEquiv A
  let f := coefficientLinearMap b
  let g := coefficientLinearMap c
  have hf : Function.Surjective f := (coefficientLinearMap_surjective_iff _).mpr hb
  have hg : Function.Surjective g := (coefficientLinearMap_surjective_iff _).mpr hc
  have hker : f.ker = (g.comp U.toLinearMap).ker := by
    ext x
    change x ∈ f.ker ↔ U x ∈ g.ker
    rw [← h]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => U.injective he ▸ hy⟩
  obtain ⟨B, hB⟩ :=
    exists_linearEquiv_of_same_kernel f (g.comp U.toLinearMap) hf (hg.comp U.surjective) hker
  refine nonempty_mulEquiv_of_quad_equiv A B.toAddEquiv fun v => ?_
  change B (quad b v) = quad c (A v)
  simpa only [f, g, U, LinearMap.comp_apply, LinearEquiv.coe_coe,
    quadraticCoordinateEquiv_apply, coefficientLinearMap_quadraticCoordinates] using
    hB (quadraticCoordinates v)

open Classical in
/-- A finite cover of the spanning kernel orbits bounds the number of Higman
classes even when the representatives are repeated. -/
theorem spanning_classes_card_le_of_kernel_cover {d k n : ℕ}
    (r : Fin n → Idx d → Fin k → ZMod 2) (hr : ∀ i, Spans (r i))
    (h : ∀ b : Idx d → Fin k → ZMod 2, Spans b →
      ∃ (i : Fin n) (A : AddAut (Fin d → ZMod 2)),
      (coefficientLinearMap (r i)).ker.map (quadraticCoordinateEquiv A).toLinearMap =
        (coefficientLinearMap b).ker) :
    ((spanning d k).image (hclass d k)).card ≤ n := by
  have hsub : (spanning d k).image (hclass d k) ⊆
      Finset.univ.image (fun i : Fin n => hclass d k (r i)) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    have hb' : Spans b := (Finset.mem_filter.mp hb).2
    obtain ⟨i, A, hA⟩ := h b hb'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
      (cls_eq_iff _ _).mpr (nonempty_mulEquiv_of_quadratic_kernel_map_eq (hr i) hb' A hA)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.spanning_classes_card_le_of_kernel_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.spanning_classes_card_le_of_kernel_cover
