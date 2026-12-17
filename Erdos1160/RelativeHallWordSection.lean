module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Quotient word sections relative to a subgroup

Choose one representative of each right coset and a word for each
representative. The subgroup coordinate is evaluated using its own
homomorphic lift.
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q]

/-- The chosen representative of a right coset of the subgroup. -/
noncomputable def hallRightCosetRep (H : Subgroup Q)
    (c : Quotient (QuotientGroup.rightRel H)) : Q := c.out

/-- The unique subgroup coordinate multiplying the chosen representative
on the left. -/
noncomputable def hallRightCosetLeft (H : Subgroup Q) (u : Q) : H := by
  let c : Quotient (QuotientGroup.rightRel H) := Quotient.mk'' u
  refine ⟨u * (hallRightCosetRep H c)⁻¹, ?_⟩
  exact QuotientGroup.rightRel_apply.mp (Quotient.exact'
    (show (Quotient.mk'' (hallRightCosetRep H c) : Quotient (QuotientGroup.rightRel H)) =
      Quotient.mk'' u from Quotient.out_eq' c))

/-- The subgroup coordinate and the chosen representative reconstruct the element. -/
theorem hallRightCosetLeft_mul_rep (H : Subgroup Q) (u : Q) :
    (hallRightCosetLeft H u : Q) * hallRightCosetRep H (Quotient.mk'' u) = u := by
  change (u * (hallRightCosetRep H (Quotient.mk'' u))⁻¹) *
    hallRightCosetRep H (Quotient.mk'' u) = u
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Left multiplication by a subgroup element preserves the right coset. -/
theorem hallRightCoset_mk_mul_left (H : Subgroup Q) (h : H) (x : Q) :
    (Quotient.mk'' ((h : Q) * x) : Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' x := by
  symm
  apply Quotient.sound'
  apply QuotientGroup.rightRel_apply.mpr
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h.property

/-- Left multiplication by a subgroup element changes only the subgroup coordinate. -/
theorem hallRightCosetLeft_mul_left (H : Subgroup Q) (h : H) (x : Q) :
    hallRightCosetLeft H ((h : Q) * x) = h * hallRightCosetLeft H x := by
  apply Subtype.ext
  change ((h : Q) * x) * (hallRightCosetRep H (Quotient.mk'' ((h : Q) * x)))⁻¹ =
    (h : Q) * (x * (hallRightCosetRep H (Quotient.mk'' x))⁻¹)
  rw [hallRightCoset_mk_mul_left, mul_assoc]

private theorem lift_relativeHall_inl {H E J I : Type*} [Group H] [Group E]
    (z : J → H) (α : H →* E) (l : I → E) (v : FreeGroup J) :
    FreeGroup.lift (Sum.elim (α ∘ z) l) (FreeGroup.map Sum.inl v) = α (FreeGroup.lift z v) := by
  have he : (FreeGroup.lift (Sum.elim (α ∘ z) l)).comp (FreeGroup.map Sum.inl) =
      α.comp (FreeGroup.lift z) := by
    apply FreeGroup.lift.symm.injective
    funext j
    simp only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
      FreeGroup.map.of, FreeGroup.lift_apply_of, Sum.elim_inl]
  exact DFunLike.congr_fun he v

/-- Choose common quotient words whose evaluation is equivariant under the
homomorphic lift of the subgroup. -/
theorem exists_relativeHall_wordSection {J I : Type*} (H : Subgroup Q)
    (z : J → H) (q : I → Q) (hz : Subgroup.closure (Set.range z) = ⊤)
    (hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤) :
    ∃ w : Q → FreeGroup (J ⊕ I),
      (∀ u, FreeGroup.lift (Sum.elim (H.subtype ∘ z) q) (w u) = u) ∧
      ∀ {E : Type*} [Group E] (α : H →* E) (l : I → E) (h : H) (x : Q),
        FreeGroup.lift (Sum.elim (α ∘ z) l) (w ((h : Q) * x)) =
          α h * FreeGroup.lift (Sum.elim (α ∘ z) l) (w x) := by
  classical
  let X := Quotient (QuotientGroup.rightRel H)
  have hsurjH := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  have hsurjQ := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hq
  let wordH : H → FreeGroup J := Function.surjInv hsurjH
  let wordQ (c : X) := Function.surjInv hsurjQ (hallRightCosetRep H c)
  have hwH (h : H) : FreeGroup.lift z (wordH h) = h := Function.surjInv_eq hsurjH h
  have hwQ (c : X) : FreeGroup.lift (Sum.elim (H.subtype ∘ z) q) (wordQ c) =
      hallRightCosetRep H c := Function.surjInv_eq hsurjQ (hallRightCosetRep H c)
  let w (u : Q) : FreeGroup (J ⊕ I) :=
    FreeGroup.map Sum.inl (wordH (hallRightCosetLeft H u)) * wordQ (Quotient.mk'' u)
  refine ⟨w, ?_, ?_⟩
  · intro u
    change FreeGroup.lift (Sum.elim (H.subtype ∘ z) q)
      (FreeGroup.map Sum.inl (wordH (hallRightCosetLeft H u)) * wordQ (Quotient.mk'' u)) = u
    rw [map_mul, lift_relativeHall_inl, hwH, hwQ]
    exact hallRightCosetLeft_mul_rep H u
  · intro E _ α l h x
    have hEval (u : Q) : FreeGroup.lift (Sum.elim (α ∘ z) l) (w u) =
        α (hallRightCosetLeft H u) *
          FreeGroup.lift (Sum.elim (α ∘ z) l) (wordQ (Quotient.mk'' u)) := by
      change FreeGroup.lift (Sum.elim (α ∘ z) l)
        (FreeGroup.map Sum.inl (wordH (hallRightCosetLeft H u)) * wordQ (Quotient.mk'' u)) = _
      rw [map_mul, lift_relativeHall_inl, hwH]
    rw [hEval ((h : Q) * x), hEval x, hallRightCosetLeft_mul_left,
      hallRightCoset_mk_mul_left, map_mul, mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.exists_relativeHall_wordSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_relativeHall_wordSection
