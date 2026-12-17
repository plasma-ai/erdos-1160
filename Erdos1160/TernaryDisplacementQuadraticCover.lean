module

public import Erdos1160.TernaryDisplacementMoving
public import Erdos1160.TernaryMovingQuadraticModels
import Erdos1160.BinaryTernaryRotationConjugacy
import all Erdos1160.BinaryFrattiniFixedTernaryAction
import all Erdos1160.BinaryTernaryInverterSplit

/-! # Quadratic models and reversers for intrinsic ternary displacements -/

@[expose] public section

namespace Erdos1160

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- The induced action on the intrinsic Frattini quotient fixes only its identity. -/
theorem displacementSubgroup_quotient_fixed_eq_one (hG : IsPGroup 2 G) (a : MulAut G)
    (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x)
    (z : displacementSubgroup a ⧸ frattini (displacementSubgroup a))
    (hz : frattiniQuotientMulAut (displacementSubgroup a) (displacementSubgroupAction a) z = z) :
    z = 1 := by
  let M := displacementSubgroup a
  let b := displacementSubgroupAction a
  let q := QuotientGroup.mk' (frattini M)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini M) z
  change q (b x) = q x at hz
  let u := x⁻¹ * b x
  have hF (y : M) : y ∈ frattini M ↔ b y = y := by
    rw [← displacementSubgroup_fixed_eq_frattini hG a ha3 ha]
    exact ⟨fun hy => Subtype.ext hy, congrArg Subtype.val⟩
  have hu : u ∈ frattini M := (QuotientGroup.eq_one_iff u).mp
    (show q u = 1 by simp only [u, map_mul, map_inv, hz, inv_mul_cancel])
  have huf := (hF u).mp hu
  have hprod : u * b u * b (b u) = 1 :=
    displacement_orbit_product_eq_one b (displacementSubgroupAction_cube a ha3) x
  rw [huf, huf] at hprod
  have hu3 : u ^ 3 = 1 := by simpa only [pow_succ, pow_zero, one_mul] using hprod
  have heq : b x = x :=
    (inv_mul_eq_one.mp (eq_one_of_binary_cube_eq_one (hG.to_subgroup M) u hu3)).symm
  exact (QuotientGroup.eq_one_iff x).mpr ((hF x).mpr heq)

private theorem ternary_moving_finrank_eq_of_free {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hfree : ∀ v, a v = v → v = 0) :
    Module.finrank (ZMod 2) (ternaryMoving a) = Module.finrank (ZMod 2) V := by
  have hF : ternaryFixed a = ⊥ := by
    ext v
    rw [mem_ternaryFixed_iff, Submodule.mem_bot]
    exact ⟨hfree v, fun h => by rw [h, map_zero]⟩
  have hsum := ternaryFixed_finrank_add_moving a ha
  have hf : Module.finrank (ZMod 2) (ternaryFixed a) = 0 := by rw [hF, finrank_bot]
  rwa [hf, zero_add] at hsum

/-- The model cover for intrinsic displacements works with any chosen fully
moving quotient rotation. The model isomorphism transports the intrinsic rotation
to a lift inducing that chosen quotient rotation. -/
theorem exists_displacementSubgroup_fixedTargetQuadraticModel (hG : IsPGroup 2 G)
    (a : MulAut G) (ha3 : a ^ 3 = 1) (ha : ∀ x ∈ frattini G, a x = x)
    {x w : ℕ} (hx : Group.rank (displacementSubgroup a) = 2 * x)
    (hw : Nat.card (frattini (displacementSubgroup a)) = 2 ^ w)
    (A : (Fin (2 * x) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * x) → ZMod 2))
    (hA : A ^ 3 = 1) (hfree : ∀ v, A v = v → v = 0) :
    let M := displacementSubgroup a
    ∃ c : Higman.FixedTargetQuadraticFamilies A w, ∃ u : Higman.HG c.val ≃* M,
      ∀ y : Higman.HG c.val, (u.symm (displacementSubgroupAction a (u y))).v = A y.v := by
  let M := displacementSubgroup a
  let b := displacementSubgroupAction a
  let V := Fin (2 * x) → ZMod 2
  have hM := hG.to_subgroup M
  have hxM : Group.rank M = 2 * x := hx
  obtain ⟨e⟩ := frattini_binary_coordinates hM
  rw [hxM] at e
  let B := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut M b))
  have hB : B ^ 3 = 1 := by
    dsimp only [B]
    rw [← map_pow, ← map_pow, ← map_pow, displacementSubgroupAction_cube a ha3,
      map_one, map_one, map_one]
  have hcoord (z : M ⧸ frattini M) :
      (e (frattiniQuotientMulAut M b z)).toAdd = B (e z).toAdd := by
    change (e (frattiniQuotientMulAut M b z)).toAdd =
      (e (frattiniQuotientMulAut M b (e.symm (e z)))).toAdd
    rw [e.symm_apply_apply]
  have hBfree (v : V) (hv : B v = v) : v = 0 := by
    obtain ⟨z, hz⟩ := e.surjective (Multiplicative.ofAdd v)
    have he : frattiniQuotientMulAut M b z = z := by
      apply e.injective
      apply Multiplicative.toAdd.injective
      rw [hcoord, hz]
      exact hv
    rw [displacementSubgroup_quotient_fixed_eq_one hG a ha3 ha z he, map_one] at hz
    exact congrArg Multiplicative.toAdd hz.symm
  obtain ⟨f, hf⟩ := exists_intertwiner_of_ternary_finrank_moving_eq hB hA
    ((ternary_moving_finrank_eq_of_free B hB hBfree).trans
      (ternary_moving_finrank_eq_of_free A hA hfree).symm)
  let e' := e.trans (AddEquiv.toMultiplicative f.toAddEquiv)
  have he' (m : M) : (e' (QuotientGroup.mk (b m))).toAdd = A (e' (QuotientGroup.mk m)).toAdd := by
    change f (e (frattiniQuotientMulAut M b (QuotientGroup.mk m))).toAdd =
      A (f (e (QuotientGroup.mk m)).toAdd)
    rw [hcoord, hf]
  obtain ⟨d, ⟨c⟩⟩ := displacementSubgroup_frattini_binary_coordinates hG a ha3 ha
  rw [Nat.card_congr c.toEquiv] at hw
  change Nat.card (Fin d → ZMod 2) = _ at hw
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hw
  have hd : d = w := Nat.pow_right_injective Nat.prime_two.one_lt hw
  subst d
  exact Higman.exists_fixedTargetQuadraticModel hM b
    (fun y hy => Subtype.ext (ha y (by
      change y ∈ (frattini G).subgroupOf M
      rw [displacementSubgroup_ambient_frattini_eq_frattini hG a ha3 ha]
      exact hy)))
    (displacementSubgroup_frattini_le_center hG a ha) A e' c he'

end Erdos1160

/-- info: 'Erdos1160.displacementSubgroup_quotient_fixed_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.displacementSubgroup_quotient_fixed_eq_one

/-- info: 'Erdos1160.exists_displacementSubgroup_fixedTargetQuadraticModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_displacementSubgroup_fixedTargetQuadraticModel
