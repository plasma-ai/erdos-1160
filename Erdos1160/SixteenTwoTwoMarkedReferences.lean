module

public import Erdos1160.SixteenTwoTwoMarkedModelTransfer
public import Erdos1160.OrderTwoActions
public import Mathlib.Algebra.Group.TypeTags.Finite

import Erdos1160.HigmanGroup
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Reference models for a primitive cyclic-sixteen square

Each reference is a semidirect product of cyclic thirty-two times cyclic two
by cyclic two. The first coordinate modulo two is the marked quotient.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The abelian index-two subgroup common to the reference constructions. -/
abbrev SixteenTwoTwoReferenceBase := Multiplicative (ZMod 32 × ZMod 2)

private def parity : ZMod 32 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 32) (ZMod 2)

private def complementData (i : Fin 3) (z : ZMod 32 × ZMod 2) : ZMod 32 × ZMod 2 :=
  if i = 0 then z else if i = 1 then (17 * z.1, z.2) else (z.1, z.2 + parity z.1)

private theorem complementData_add (i : Fin 3) (z w : ZMod 32 × ZMod 2) :
    complementData i (z + w) = complementData i z + complementData i w := by
  unfold complementData
  split_ifs
  · rfl
  · exact Prod.ext (mul_add _ _ _) rfl
  · exact Prod.ext rfl (by
      change z.2 + w.2 + parity (z.1 + w.1) = (z.2 + parity z.1) + (w.2 + parity w.1)
      rw [map_add]
      ac_rfl)

private theorem complementData_involutive :
    ∀ (i : Fin 3) (z : ZMod 32 × ZMod 2), complementData i (complementData i z) = z := by
  decide +kernel

private def complementAut (i : Fin 3) : MulAut SixteenTwoTwoReferenceBase :=
  (show (ZMod 32 × ZMod 2) ≃+ (ZMod 32 × ZMod 2) from
    { toFun := complementData i
      invFun := complementData i
      left_inv := complementData_involutive i
      right_inv := complementData_involutive i
      map_add' := complementData_add i }).toMultiplicative

/-- The complementary cyclic group acts by the prescribed involution. -/
@[no_expose] def sixteenTwoTwoReferenceComplementAction (i : Fin 3) :
    Multiplicative (ZMod 2) →* MulAut SixteenTwoTwoReferenceBase :=
  orderTwoActionOfInvolutive (complementAut i) (complementData_involutive i)

/-- The group underlying one marked reference. -/
abbrev SixteenTwoTwoReferenceGroup (i : Fin 3) :=
  SixteenTwoTwoReferenceBase ⋊[sixteenTwoTwoReferenceComplementAction i] Multiplicative (ZMod 2)

instance (i : Fin 3) : Fintype (SixteenTwoTwoReferenceGroup i) :=
  Fintype.ofEquiv (SixteenTwoTwoReferenceBase × Multiplicative (ZMod 2))
    (SemidirectProduct.equivProd (φ := sixteenTwoTwoReferenceComplementAction i)).symm

/-- Each marked reference has order 128. -/
theorem card_sixteenTwoTwoReferenceGroup (i : Fin 3) :
    Nat.card (SixteenTwoTwoReferenceGroup i) = 128 := by
  rw [Nat.card_congr SemidirectProduct.equivProd]
  simp only [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private def evenCoordinate (z : ZMod 16) : ZMod 32 := 2 * (z.val : ZMod 32)

private theorem evenCoordinate_add : ∀ z w : ZMod 16,
    evenCoordinate (z + w) = evenCoordinate z + evenCoordinate w := by
  decide +kernel

private def evenBase (z : SixteenTwoTwoKernel) : SixteenTwoTwoReferenceBase :=
  Multiplicative.ofAdd (evenCoordinate z.toAdd.1, z.toAdd.2.1)

private theorem evenBase_mul (z w : SixteenTwoTwoKernel) :
    evenBase (z * w) = evenBase z * evenBase w := by
  apply Multiplicative.toAdd.injective
  exact Prod.ext (evenCoordinate_add _ _) rfl

private theorem sixteenTwoTwoReferenceComplementAction_evenBase : ∀ (i : Fin 3) (q : Multiplicative (ZMod 2))
    (z : SixteenTwoTwoKernel), sixteenTwoTwoReferenceComplementAction i q (evenBase z) = evenBase z := by
  decide +kernel

private def inlData (i : Fin 3) (z : SixteenTwoTwoKernel) : SixteenTwoTwoReferenceGroup i :=
  ⟨evenBase z, Multiplicative.ofAdd z.toAdd.2.2⟩

private def fromEven (i : Fin 3) (z : SixteenTwoTwoReferenceGroup i) : SixteenTwoTwoKernel :=
  let half : ℕ := z.left.toAdd.1.val / 2
  Multiplicative.ofAdd ((half : ZMod 16), z.left.toAdd.2, z.right.toAdd)

private theorem fromEven_inlData :
    ∀ (i : Fin 3) (z : SixteenTwoTwoKernel), fromEven i (inlData i z) = z := by
  decide +kernel

private theorem inlData_injective (i : Fin 3) : Function.Injective (inlData i) :=
  Function.LeftInverse.injective (fromEven_inlData i)

private theorem inlData_mul (i : Fin 3) (z w : SixteenTwoTwoKernel) :
    inlData i (z * w) = inlData i z * inlData i w := by
  apply SemidirectProduct.ext
  · change evenBase (z * w) = evenBase z *
      sixteenTwoTwoReferenceComplementAction i (Multiplicative.ofAdd z.toAdd.2.2) (evenBase w)
    rw [sixteenTwoTwoReferenceComplementAction_evenBase, evenBase_mul]
  · rfl

private def inl (i : Fin 3) : SixteenTwoTwoKernel →* SixteenTwoTwoReferenceGroup i where
  toFun := inlData i
  map_one' := rfl
  map_mul' := inlData_mul i

private theorem action_parity : ∀ (i : Fin 3) (q : Multiplicative (ZMod 2)) (z : SixteenTwoTwoReferenceBase),
    parity ((sixteenTwoTwoReferenceComplementAction i q z).toAdd.1) = parity (z.toAdd.1) := by
  decide +kernel

private def rightHom (i : Fin 3) : SixteenTwoTwoReferenceGroup i →* SixteenTwoTwoBinaryOne where
  toFun z := Multiplicative.ofAdd (fun _ => parity z.left.toAdd.1)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext j
    exact map_zero parity
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    funext j
    change parity (z.left.toAdd.1 + (sixteenTwoTwoReferenceComplementAction i z.right w.left).toAdd.1) =
      parity z.left.toAdd.1 + parity w.left.toAdd.1
    rw [map_add, action_parity]

private def lift (i : Fin 3) : SixteenTwoTwoReferenceGroup i :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))

private theorem inl_in_rightHom_ker :
    ∀ (i : Fin 3) (z : SixteenTwoTwoKernel), rightHom i (inl i z) = 1 := by
  decide +kernel

private theorem evenCoordinate_half : ∀ w : ZMod 32, parity w = 0 →
    evenCoordinate ((↑(w.val / 2) : ZMod 16)) = w := by
  decide +kernel

private theorem inlData_fromEven_of_rightHom_eq_one (i : Fin 3) (z : SixteenTwoTwoReferenceGroup i)
    (h : rightHom i z = 1) : inlData i (fromEven i z) = z := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    exact Prod.ext (evenCoordinate_half z.left.toAdd.1
      (congrArg (fun q : SixteenTwoTwoBinaryOne => q.toAdd 0) h)) rfl
  · rfl

private theorem rightHom_lift : ∀ i : Fin 3,
    rightHom i (lift i) = Multiplicative.ofAdd (Pi.single (0 : Fin 1) (1 : ZMod 2)) := by
  decide +kernel

private theorem rightHom_surj (i : Fin 3) : Function.Surjective (rightHom i) := by
  intro q
  rcases Higman.zmod_two_cases (q.toAdd 0) with hq | hq
  · refine ⟨1, ?_⟩
    rw [map_one]
    apply Multiplicative.toAdd.injective
    funext j
    rw [Subsingleton.elim j 0]
    exact hq.symm
  · refine ⟨lift i, ?_⟩
    rw [rightHom_lift i]
    apply Multiplicative.toAdd.injective
    funext j
    rw [Subsingleton.elim j 0]
    simpa using hq.symm

private theorem lift_square : ∀ i : Fin 3, lift i ^ 2 = inl i sixteenTwoTwoSquare := by
  decide +kernel

/-- The three explicit reference extensions and their primitive lifts. -/
@[no_expose] def sixteenTwoTwoMarkedReference (i : Fin 3) :
    SixteenTwoTwoMarkedReference (SixteenTwoTwoReferenceGroup i) where
  extension :=
    { inl := inl i
      rightHom := rightHom i
      inl_injective := inlData_injective i
      range_inl_eq_ker_rightHom := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩
          exact MonoidHom.mem_ker.mpr (inl_in_rightHom_ker i z)
        · intro z hz
          exact ⟨fromEven i z, inlData_fromEven_of_rightHom_eq_one i z
            (MonoidHom.mem_ker.mp hz)⟩
      rightHom_surjective := rightHom_surj i }
  lift := lift i
  lift_quotient := rightHom_lift i
  lift_square := lift_square i

/-- The three actions of the distinguished lift on its marked subgroup. -/
def sixteenTwoTwoReferenceConjugation (i : Fin 3) (z : SixteenTwoTwoKernel) :
    SixteenTwoTwoKernel :=
  if i = 0 then z
  else if i = 1 then
    Multiplicative.ofAdd (z.toAdd.1 + 8 * (z.toAdd.2.2.val : ZMod 16), z.toAdd.2.1, z.toAdd.2.2)
  else Multiplicative.ofAdd (z.toAdd.1, z.toAdd.2.1 + z.toAdd.2.2, z.toAdd.2.2)

private theorem inlData_lift_conj :
    ∀ (i : Fin 3) (z : SixteenTwoTwoKernel),
      lift i * inl i z * (lift i)⁻¹ = inl i (sixteenTwoTwoReferenceConjugation i z) := by
  decide +kernel

/-- The explicit conjugation formulas hold in all three marked references. -/
theorem sixteenTwoTwoMarkedReference_conjAct (i : Fin 3) (z : SixteenTwoTwoKernel) :
    (sixteenTwoTwoMarkedReference i).extension.conjAct (sixteenTwoTwoMarkedReference i).lift z =
      sixteenTwoTwoReferenceConjugation i z := by
  apply (sixteenTwoTwoMarkedReference i).extension.inl_injective
  rw [(sixteenTwoTwoMarkedReference i).extension.inl_conjAct_comm]
  exact inlData_lift_conj i z

private theorem sixteenTwoTwoReferenceComplementAction_zero : ∀ (q : Multiplicative (ZMod 2)) (z : SixteenTwoTwoReferenceBase),
    sixteenTwoTwoReferenceComplementAction 0 q z = z := by
  decide +kernel

private theorem centralCondition_of_referenceConjugation_fixed :
    ∀ (i : Fin 3) (z : SixteenTwoTwoKernel),
      sixteenTwoTwoReferenceConjugation i z = z → i = 0 ∨ z.toAdd.2.2 = 0 := by
  decide +kernel

private theorem inl_mem_center_iff (i : Fin 3) (z : SixteenTwoTwoKernel) :
    inl i z ∈ Subgroup.center (SixteenTwoTwoReferenceGroup i) ↔
      i = 0 ∨ z.toAdd.2.2 = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hz : inl i (sixteenTwoTwoReferenceConjugation i z) = inl i z := by
      rw [← inlData_lift_conj, h (lift i), mul_inv_cancel_right]
    exact centralCondition_of_referenceConjugation_fixed i z (inlData_injective i hz)
  · rintro (rfl | hz) w
    · apply SemidirectProduct.ext
      · change w.left * sixteenTwoTwoReferenceComplementAction 0 w.right (evenBase z) =
          evenBase z * sixteenTwoTwoReferenceComplementAction 0 (Multiplicative.ofAdd z.toAdd.2.2) w.left
        rw [sixteenTwoTwoReferenceComplementAction_zero, sixteenTwoTwoReferenceComplementAction_zero, mul_comm]
      · exact mul_comm _ _
    · apply SemidirectProduct.ext
      · change w.left * sixteenTwoTwoReferenceComplementAction i w.right (evenBase z) =
          evenBase z * sixteenTwoTwoReferenceComplementAction i (Multiplicative.ofAdd z.toAdd.2.2) w.left
        have hq : (Multiplicative.ofAdd z.toAdd.2.2 : Multiplicative (ZMod 2)) = 1 := hz
        rw [sixteenTwoTwoReferenceComplementAction_evenBase, hq, map_one, MulAut.one_apply, mul_comm]
      · exact mul_comm _ _

/-- In the two nonabelian references, the central corrections in the mark
are exactly the elements with zero final coordinate. -/
theorem card_sixteenTwoTwoReference_center_inf_mark (i : Fin 3) :
    Nat.card ((Subgroup.center (SixteenTwoTwoReferenceGroup i)) ⊓
      (sixteenTwoTwoMarkedReference i).extension.inl.range : Subgroup _) =
      if i = 0 then 64 else 32 := by
  let Z := Subgroup.center (SixteenTwoTwoReferenceGroup i)
  let J := (sixteenTwoTwoMarkedReference i).extension.inl.range
  let e : SixteenTwoTwoKernel ≃* J :=
    MonoidHom.ofInjective (sixteenTwoTwoMarkedReference i).extension.inl_injective
  have he (z : SixteenTwoTwoKernel) :
      (i = 0 ∨ z.toAdd.2.2 = 0) ↔ (e z : SixteenTwoTwoReferenceGroup i) ∈ Z :=
    (inl_mem_center_iff i z).symm
  let f : {w : J // (w : SixteenTwoTwoReferenceGroup i) ∈ Z} ≃ ↥(Z ⊓ J) :=
    { toFun := fun w => ⟨w.1.1, w.2, w.1.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.2⟩, w.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcount : ∀ j : Fin 3,
      Fintype.card {z : SixteenTwoTwoKernel // j = 0 ∨ z.toAdd.2.2 = 0} =
        if j = 0 then 64 else 32 := by
    decide +kernel
  rw [Nat.card_congr ((Equiv.subtypeEquiv e.toEquiv he).trans f).symm,
    Nat.card_eq_fintype_card]
  exact hcount i

end Erdos1160
