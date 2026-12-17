module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Involutions of the elementary abelian group of order twenty-five

An automorphism is determined by its two basis images. The square is the identity
exactly when the induced linear map sends both images back to the basis vectors.
-/

@[expose] public section

namespace Erdos1160

private abbrev Plane := ZMod 5 × ZMod 5

private abbrev E25 := Multiplicative Plane

private abbrev Columns := Plane × Plane

private def firstBasis : Plane := (1, 0)

private def secondBasis : Plane := (0, 1)

private def columns (α : MulAut E25) : Columns :=
  ((α (Multiplicative.ofAdd firstBasis)).toAdd, (α (Multiplicative.ofAdd secondBasis)).toAdd)

private def applyColumns (c : Columns) (v : Plane) : Plane :=
  v.1 • c.1 + v.2 • c.2

private theorem columns_apply (α : MulAut E25) (v : Plane) :
    (α (Multiplicative.ofAdd v)).toAdd = applyColumns (columns α) v := by
  let a : Plane ≃+ Plane := α.toAdditive
  let f : Plane →ₗ[ZMod 5] Plane := a.toAddMonoidHom.toZModLinearMap 5
  have hv : v.1 • firstBasis + v.2 • secondBasis = v := by
    apply Prod.ext <;> simp [firstBasis, secondBasis]
  change f v = applyColumns (columns α) v
  conv_lhs => rw [← hv]
  rw [map_add, map_smul, map_smul]
  rfl

private theorem columns_injective : Function.Injective columns := by
  intro α β h
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change (α (Multiplicative.ofAdd x.toAdd)).toAdd =
    (β (Multiplicative.ofAdd x.toAdd)).toAdd
  rw [columns_apply, columns_apply, h]

private def squaresToOne (c : Columns) : Prop :=
  applyColumns c c.1 = firstBasis ∧ applyColumns c c.2 = secondBasis

private instance : DecidablePred squaresToOne := fun c => by
  unfold squaresToOne
  infer_instance

set_option maxRecDepth 10000 in
private theorem card_squaresToOne : Nat.card {c : Columns // squaresToOne c} = 32 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem squaresToOne_columns {α : MulAut E25} (hα : α ^ 2 = 1) :
    squaresToOne (columns α) := by
  have hsq (v : Plane) : (α (α (Multiplicative.ofAdd v))).toAdd = v := by
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply, toAdd_ofAdd] using
      congrArg (fun u : MulAut E25 => (u (Multiplicative.ofAdd v)).toAdd) hα
  constructor
  · rw [← columns_apply α ((columns α).1)]
    exact hsq firstBasis
  · rw [← columns_apply α ((columns α).2)]
    exact hsq secondBasis

/-- At most 32 automorphisms of the elementary abelian group of order 25 square to the identity. -/
theorem card_involutive_mulAut_elementary_twenty_five_le :
    Nat.card {α : MulAut (Multiplicative (ZMod 5 × ZMod 5)) // α ^ 2 = 1} ≤ 32 := by
  let code (α : {α : MulAut E25 // α ^ 2 = 1}) : {c : Columns // squaresToOne c} :=
    ⟨columns α.val, squaresToOne_columns α.property⟩
  have hcode : Function.Injective code := fun _ _ h =>
    Subtype.ext (columns_injective (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective code hcode).trans_eq card_squaresToOne

end Erdos1160

/--
info: 'Erdos1160.card_involutive_mulAut_elementary_twenty_five_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_involutive_mulAut_elementary_twenty_five_le
