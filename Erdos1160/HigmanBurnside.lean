module

public import Erdos1160.HigmanCount
public import Erdos1160.HigmanQuadraticAction
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

open Classical in
/-- The orbits of spanning coefficient families correspond bijectively to the
isomorphism classes represented by those families. -/
noncomputable def spanningOrbitClassEquiv (d k : ℕ) :
    MulAction.orbitRel.Quotient (BinaryCoordinateChange d k) (SpanningFamily d k) ≃
      ↥((spanning d k).image (hclass d k)) := by
  let C := ↥((spanning d k).image (hclass d k))
  let f (b : SpanningFamily d k) : C :=
    ⟨hclass d k b.val, mem_image.mpr ⟨b.val, mem_filter.mpr ⟨mem_univ _, b.property⟩, rfl⟩⟩
  let F : MulAction.orbitRel.Quotient (BinaryCoordinateChange d k) (SpanningFamily d k) → C :=
    Quotient.lift f (by
      intro a b h
      apply Subtype.ext
      have hs := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      obtain ⟨e⟩ := (nonempty_mulEquiv_iff_exists_smul_eq b a).mpr hs
      exact (cls_eq_iff _ _).mpr ⟨e.symm⟩)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b h
    have he : hclass d k b.val = hclass d k a.val := (congrArg Subtype.val h).symm
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    exact (nonempty_mulEquiv_iff_exists_smul_eq b a).mp ((cls_eq_iff _ _).mp he)
  · intro c
    obtain ⟨b, hb, he⟩ := mem_image.mp c.property
    have hs := (mem_filter.mp hb).2
    exact ⟨⟦(⟨b, hs⟩ : SpanningFamily d k)⟧, Subtype.ext he⟩

open Classical in
/-- The exact per-dimension number of classes satisfies Burnside's fixed-point sum. -/
theorem spanning_classes_mul_card_eq_sum_fixedBy (d k : ℕ) [Fintype (BinaryCoordinateChange d k)] :
    #((spanning d k).image (hclass d k)) * Nat.card (BinaryCoordinateChange d k) =
      ∑ g : BinaryCoordinateChange d k, Nat.card (MulAction.fixedBy (SpanningFamily d k) g) := by
  rw [← Nat.card_eq_finsetCard, ← Nat.card_congr (spanningOrbitClassEquiv d k), ← Nat.card_prod,
    ← Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup
      (BinaryCoordinateChange d k) (SpanningFamily d k)), Nat.card_sigma]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.spanning_classes_mul_card_eq_sum_fixedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.spanning_classes_mul_card_eq_sum_fixedBy
