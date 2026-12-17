module

public import Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryInvariantPlanes
import Mathlib.Data.Fintype.Perm

/-!
# Involutive actions on a fixed binary plane

An automorphism of a binary plane acts faithfully on its three nonzero
vectors. An involutive inverter therefore has at most four choices for
its action on a fixed plane, including the identity.
-/

@[expose] public section

namespace Erdos1160

private theorem card_three_point_involutions :
    Nat.card {p : Equiv.Perm (Fin 3) // p ^ 2 = 1} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- A binary plane has at most four automorphisms squaring to the identity. -/
theorem card_binary_plane_involutions_le_four (hV : Module.finrank (ZMod 2) V = 2) :
    Nat.card {b : V ≃ₗ[ZMod 2] V // b ^ 2 = 1} ≤ 4 := by
  classical
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let X := {x : V // x ≠ 0}
  let : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 3 := by
    rw [Fintype.card_eq_nat_card]
    change Nat.card {x : V // x ≠ 0} = 3
    rw [card_nonzero, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hV]
    decide
  let e : X ≃ Fin 3 := Fintype.equivFinOfCardEq hX
  let act : (V ≃ₗ[ZMod 2] V) →* Equiv.Perm X :=
    { toFun := fun b => b.toEquiv.subtypeEquiv (fun x => not_congr b.map_eq_zero_iff.symm)
      map_one' := Equiv.ext fun _ => rfl
      map_mul' := fun _ _ => Equiv.ext fun _ => rfl }
  have hinj : Function.Injective act := by
    intro b c h
    apply LinearEquiv.ext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact congrArg (fun p : Equiv.Perm X => (p ⟨x, hx⟩ : V)) h
  let f := e.permCongrHom.toMonoidHom.comp act
  let encode (b : {b : V ≃ₗ[ZMod 2] V // b ^ 2 = 1}) : {p : Equiv.Perm (Fin 3) // p ^ 2 = 1} :=
    ⟨f b.val, by rw [← map_pow, b.property, map_one]⟩
  have hcode : Function.Injective encode := by
    intro b c h
    exact Subtype.ext (hinj (e.permCongrHom.injective (congrArg Subtype.val h)))
  exact (Nat.card_le_card_of_injective encode hcode).trans_eq card_three_point_involutions

omit [Finite V] in
private theorem ternaryFixed_of_binary_inverter {a : V ≃ₗ[ZMod 2] V}
    (ha : a ^ 3 = 1) (b : BinaryInverters a) (x : ternaryFixed a) :
    b.val x ∈ ternaryFixed a := by
  have hx := (mem_ternaryFixed_iff a x).mp x.property
  have he : b.val (x : V) = a (a (b.val (x : V))) :=
    (congrArg b.val hx.symm).trans (inverter_apply ha b.property.2 x)
  exact (mem_ternaryFixed_iff a _).mpr
    ((congrArg a he).trans (ternary_cube_apply ha (b.val (x : V))))

/-- With a fixed plane, the fixed-space restriction adds at most four choices
to the moving-space restriction of an involutive inverter. -/
theorem card_binary_inverters_le_four_mul_moving
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hf : Module.finrank (ZMod 2) (ternaryFixed a) = 2) :
    Nat.card (BinaryInverters a) ≤ 4 * Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_injective (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) :=
    Finite.of_injective (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  let fixed (b : BinaryInverters a) : F ≃ₗ[ZMod 2] F :=
    binaryRestrict F b.val (ternaryFixed_of_binary_inverter ha b)
  have hfixed (b : BinaryInverters a) : fixed b ^ 2 = 1 := by
    rw [pow_two]
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change b.val (b.val (x : V)) = (x : V)
    have h := b.property.1
    rw [pow_two] at h
    exact DFunLike.congr_fun h (x : V)
  let encode (b : BinaryInverters a) : {e : F ≃ₗ[ZMod 2] F // e ^ 2 = 1} ×
      BinaryInverters (ternaryMovingRotation a ha) :=
    (⟨fixed b, hfixed b⟩,
      ⟨ternaryMovingInverter a b.val ha b.property.2,
        ternaryMovingInverter_sq a b.val ha b.property.2 b.property.1,
        ternaryMovingInverter_mul_rotation a b.val ha b.property.2⟩)
  have hinj : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have hx : x ∈ ternaryFixed a ⊔ ternaryMoving a := by
      rw [(ternaryFixed_isCompl_moving a ha).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hy' : b.val y = c.val y :=
      congrArg (fun p => ((p.1.val ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z :=
      congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have h := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_binary_plane_involutions_le_four hf))

end Erdos1160

/-- info: 'Erdos1160.card_binary_plane_involutions_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_plane_involutions_le_four

/-- info: 'Erdos1160.card_binary_inverters_le_four_mul_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_four_mul_moving
