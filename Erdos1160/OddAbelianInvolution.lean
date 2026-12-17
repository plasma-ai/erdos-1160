module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Involutions of finite abelian groups of odd order

Every involution of an abelian group of odd order splits the group as a product of
its fixed and inverted subgroups. Squaring is bijective on the group, so each
element splits by taking square roots of its product and quotient with its image.
-/

@[expose] public section

namespace Erdos1160

variable {A : Type*} [CommGroup A]

/-- The subgroup of elements fixed by the automorphism. -/
def involutionFixedSubgroup (α : MulAut A) : Subgroup A :=
  α.toMonoidHom.eqLocus (MonoidHom.id A)

/-- The subgroup of elements sent to their inverses by the automorphism. -/
def involutionInvertedSubgroup (α : MulAut A) : Subgroup A :=
  α.toMonoidHom.eqLocus invMonoidHom

/-- The multiplication map from the fixed and inverted subgroups is an isomorphism. -/
theorem exists_mulEquiv_fixed_inverted (hA : Odd (Nat.card A)) (α : MulAut A)
    (hα : Function.Involutive α) :
    ∃ e : involutionFixedSubgroup α × involutionInvertedSubgroup α ≃* A,
      ∀ x, e x = (x.1 : A) * (x.2 : A) := by
  obtain ⟨k, hk⟩ := hA
  have hroot (x : A) : (x ^ 2) ^ (k + 1) = x := by
    rw [← pow_mul, show 2 * (k + 1) = Nat.card A + 1 by omega,
      pow_succ, pow_card_eq_one', one_mul]
  let P := involutionFixedSubgroup α
  let N := involutionInvertedSubgroup α
  let f : P × N →* A :=
    { toFun := fun x => (x.1 : A) * (x.2 : A)
      map_one' := one_mul 1
      map_mul' := fun x y => mul_mul_mul_comm (x.1 : A) (y.1 : A) (x.2 : A) (y.2 : A) }
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hp : α (x.1 : A) = (x.1 : A) := x.1.property
    have hn : α (x.2 : A) = (x.2 : A)⁻¹ := x.2.property
    have hprod : (x.1 : A) * (x.2 : A) = 1 := hx
    have himage := congrArg α hprod
    rw [map_mul, map_one, hp, hn] at himage
    have hinv : (x.2 : A)⁻¹ = (x.2 : A) := mul_left_cancel (himage.trans hprod.symm)
    have hsq : (x.2 : A) ^ 2 = 1 := by
      calc
        (x.2 : A) ^ 2 = (x.2 : A) * (x.2 : A)⁻¹ :=
          (pow_two _).trans (congrArg ((x.2 : A) * ·) hinv.symm)
        _ = 1 := mul_inv_cancel _
    have hn1 : (x.2 : A) = 1 := by rw [← hroot (x.2 : A), hsq, one_pow]
    have hp1 : (x.1 : A) = 1 := by simpa only [hn1, mul_one] using hprod
    exact Prod.ext (Subtype.ext hp1) (Subtype.ext hn1)
  have hs : Function.Surjective f := by
    intro x
    have hp : x * α x ∈ P := by
      change α (x * α x) = x * α x
      rw [map_mul, hα, mul_comm]
    have hn : x * (α x)⁻¹ ∈ N := by
      change α (x * (α x)⁻¹) = (x * (α x)⁻¹)⁻¹
      rw [map_mul, map_inv, hα, mul_inv_rev, inv_inv]
    let u : P := ⟨x * α x, hp⟩
    let v : N := ⟨x * (α x)⁻¹, hn⟩
    refine ⟨(u ^ (k + 1), v ^ (k + 1)), ?_⟩
    change (x * α x) ^ (k + 1) * (x * (α x)⁻¹) ^ (k + 1) = x
    rw [← mul_pow, mul_mul_mul_comm x (α x) x (α x)⁻¹, mul_inv_cancel, mul_one,
      ← pow_two, hroot]
  exact ⟨MulEquiv.ofBijective f ⟨hf, hs⟩, fun _ => rfl⟩

end Erdos1160

/--
info: 'Erdos1160.exists_mulEquiv_fixed_inverted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_mulEquiv_fixed_inverted
