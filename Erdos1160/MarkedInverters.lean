module

public import Erdos1160.FixedInvolutions
public import Erdos1160.BinaryTernaryMovingUniform
public import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.FrattiniCoordinates
import Erdos1160.FrattiniFixedPointLifts
import Erdos1160.FrattiniMixedLangOrbitCount
import Erdos1160.InverterKernelCount
import all Erdos1160.BinaryTernaryInverterSplit

/-! # Inverters with a common fixed vector -/

@[expose] public section

namespace Erdos1160

theorem binary_marked_inverters_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card {p : BinaryInverters a × V // a p.2 = p.2 ∧ p.1.val p.2 = p.2} ≤
      binaryFixedSum (Module.finrank (ZMod 2) (ternaryFixed a)) *
        Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_injective (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) :=
    Finite.of_injective (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  have hmap (b : BinaryInverters a) (x : F) : b.val x ∈ F := by
    have hx := (mem_ternaryFixed_iff a x).mp x.property
    have he : b.val (x : V) = a (a (b.val (x : V))) :=
      (congrArg b.val hx.symm).trans (inverter_apply ha b.property.2 x)
    exact (mem_ternaryFixed_iff a _).mpr
      ((congrArg a he).trans (ternary_cube_apply ha (b.val x)))
  let I₀ := {e : F ≃ₗ[ZMod 2] F // Function.Involutive e}
  let fixed (b : BinaryInverters a) : I₀ := ⟨binaryRestrict F b.val (hmap b), by
    intro x
    apply Subtype.ext
    change b.val (b.val x) = (x : V)
    exact DFunLike.congr_fun b.property.1 (x : V)⟩
  let I := {p : (F ≃ₗ[ZMod 2] F) × F // Function.Involutive p.1 ∧ p.1 p.2 = p.2}
  let A := {p : BinaryInverters a × V // a p.2 = p.2 ∧ p.1.val p.2 = p.2}
  let encode (p : A) : I × BinaryInverters (ternaryMovingRotation a ha) :=
    let b := p.val.1
    (⟨⟨(fixed b).val, ⟨p.val.2, (mem_ternaryFixed_iff a _).mpr p.property.1⟩⟩,
      (fixed b).property, Subtype.ext p.property.2⟩,
      ⟨ternaryMovingInverter a b.val ha b.property.2,
        ternaryMovingInverter_sq a b.val ha b.property.2 b.property.1,
        ternaryMovingInverter_mul_rotation a b.val ha b.property.2⟩)
  have hinj : Function.Injective encode := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    case snd => exact congrArg (fun z => z.1.val.2.val) h
    let b := p.val.1
    let c := q.val.1
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have hx : x ∈ ternaryFixed a ⊔ ternaryMoving a := by
      rw [(ternaryFixed_isCompl_moving a ha).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hy' : b.val y = c.val y := congrArg (fun p => ((p.1.val.1 ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z := congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have hc := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod] at hc
  have hI : Nat.card I ≤ binaryFixedSum (Module.finrank (ZMod 2) F) :=
    card_binary_involution_fixed_le
  exact hc.trans (Nat.mul_le_mul_right _ hI)

end Erdos1160

/-- info: 'Erdos1160.binary_marked_inverters_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_marked_inverters_le
