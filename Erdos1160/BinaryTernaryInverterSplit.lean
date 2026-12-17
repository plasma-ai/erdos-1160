module

public import Erdos1160.BinaryFixedFreeInverters
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Restricting an inverter to the moving space of a binary rotation

The trace of an order-three rotation projects onto its fixed space.
Its kernel is a complementary subspace preserved by every inverter.
If the fixed space has dimension at most one, an inverter is determined
by its restriction to the moving space.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem binary_add_self (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem binary_equiv_one_apply (x : V) : (1 : V ≃ₗ[ZMod 2] V) x = x := rfl

private theorem ternary_cube_apply {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1) (x : V) :
    α (α (α x)) = x := by
  have h := congrArg (fun a : V ≃ₗ[ZMod 2] V => a x) hα
  simpa only [pow_succ', LinearEquiv.mul_apply, pow_zero, binary_equiv_one_apply] using h

private theorem inverter_apply {α β : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hβ : β * α = α⁻¹ * β) (x : V) :
    β (α x) = α (α (β x)) := by
  have hi : α⁻¹ = α ^ 2 := by
    exact (eq_inv_of_mul_eq_one_left (show α ^ 2 * α = 1 by rwa [← pow_succ])).symm
  rw [hi] at hβ
  have h := congrArg (fun a : V ≃ₗ[ZMod 2] V => a x) hβ
  simpa only [LinearEquiv.mul_apply, pow_two] using h

/-- The sum of the first three powers of a binary rotation. -/
def ternaryTrace (α : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V :=
  LinearMap.id + α.toLinearMap + α.toLinearMap.comp α.toLinearMap

/-- The fixed space of a binary rotation. -/
def ternaryFixed (α : V ≃ₗ[ZMod 2] V) : Submodule (ZMod 2) V :=
  (α.toLinearMap - LinearMap.id).ker

/-- The kernel of the trace of a binary rotation. -/
def ternaryMoving (α : V ≃ₗ[ZMod 2] V) : Submodule (ZMod 2) V :=
  (ternaryTrace α).ker

@[simp]
theorem mem_ternaryFixed_iff (α : V ≃ₗ[ZMod 2] V) (x : V) :
    x ∈ ternaryFixed α ↔ α x = x := by
  change α x - x = 0 ↔ α x = x
  exact sub_eq_zero

private theorem ternary_trace_fixed (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) (x : V) :
    ternaryTrace α x ∈ ternaryFixed α := by
  rw [mem_ternaryFixed_iff]
  change α (x + α x + α (α x)) = x + α x + α (α x)
  rw [map_add, map_add, ternary_cube_apply hα]
  ac_rfl

private theorem ternary_trace_of_fixed (α : V ≃ₗ[ZMod 2] V) {x : V}
    (hx : x ∈ ternaryFixed α) : ternaryTrace α x = x := by
  have hx' := (mem_ternaryFixed_iff α x).mp hx
  change x + α x + α (α x) = x
  rw [hx', hx', binary_add_self, zero_add]

/-- The fixed space and the kernel of the trace are complementary. -/
theorem ternaryFixed_isCompl_moving (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) :
    IsCompl (ternaryFixed α) (ternaryMoving α) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · intro x hx
    have hxTrace := ternary_trace_of_fixed α hx.1
    have hxZero : ternaryTrace α x = 0 := hx.2
    simpa only [Submodule.mem_bot] using hxTrace.symm.trans hxZero
  · intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨ternaryTrace α x, ternary_trace_fixed α hα x, x - ternaryTrace α x, ?_, ?_⟩
    · change ternaryTrace α (x - ternaryTrace α x) = 0
      rw [map_sub, ternary_trace_of_fixed α (ternary_trace_fixed α hα x), sub_self]
    · rw [add_comm, sub_add_cancel]

/-- The fixed and moving dimensions add to the ambient dimension. -/
theorem ternaryFixed_finrank_add_moving [Finite V] (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) :
    Module.finrank (ZMod 2) (ternaryFixed α) + Module.finrank (ZMod 2) (ternaryMoving α) =
      Module.finrank (ZMod 2) V := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  exact Submodule.finrank_add_eq_of_isCompl (ternaryFixed_isCompl_moving α hα)

private theorem ternary_trace_rotation (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) (x : V) :
    ternaryTrace α (α x) = ternaryTrace α x := by
  change α x + α (α x) + α (α (α x)) = x + α x + α (α x)
  rw [ternary_cube_apply hα]
  ac_rfl

private theorem ternary_trace_inverter (α β : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1)
    (hβ : β * α = α⁻¹ * β) (x : V) :
    ternaryTrace α (β x) = β (ternaryTrace α x) := by
  have hβ₂ : β (α (α x)) = α (β x) := by
    calc
      _ = α (α (β (α x))) := inverter_apply hα hβ (α x)
      _ = α (α (α (α (β x)))) := congrArg (fun y => α (α y)) (inverter_apply hα hβ x)
      _ = α (β x) := congrArg α (ternary_cube_apply hα (β x))
  change β x + α (β x) + α (α (β x)) = β (x + α x + α (α x))
  rw [map_add, map_add, inverter_apply hα hβ x, hβ₂]
  ac_rfl

private noncomputable def binaryRestrict [Finite V] (W : Submodule (ZMod 2) V)
    (e : V ≃ₗ[ZMod 2] V) (h : ∀ x : W, e x ∈ W) : W ≃ₗ[ZMod 2] W := by
  let f : W →ₗ[ZMod 2] W :=
    (e.toLinearMap.comp W.subtype).codRestrict W h
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val hxy
  exact LinearEquiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

/-- The rotation induced on the moving part. -/
@[no_expose] noncomputable def ternaryMovingRotation [Finite V] (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) :
    ternaryMoving α ≃ₗ[ZMod 2] ternaryMoving α :=
  binaryRestrict (ternaryMoving α) α (fun x => (ternary_trace_rotation α hα x).trans x.property)

@[simp]
theorem coe_ternaryMovingRotation_apply [Finite V] (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1)
    (x : ternaryMoving α) : (ternaryMovingRotation α hα x : V) = α x := by
  unfold ternaryMovingRotation binaryRestrict
  rfl

/-- The rotation on the moving part still has cube equal to the identity. -/
theorem ternaryMovingRotation_cube [Finite V] (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) :
    (ternaryMovingRotation α hα) ^ 3 = 1 := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  simpa only [pow_succ', LinearEquiv.mul_apply, pow_zero, binary_equiv_one_apply,
    coe_ternaryMovingRotation_apply] using ternary_cube_apply hα (x : V)

/-- The induced rotation has no nonzero fixed vector. -/
theorem ternaryMovingRotation_free [Finite V] (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1)
    (x : ternaryMoving α) (hx : ternaryMovingRotation α hα x = x) : x = 0 := by
  have hxFixed : (x : V) ∈ ternaryFixed α :=
    (mem_ternaryFixed_iff α x).mpr (congrArg Subtype.val hx)
  apply Subtype.ext
  exact (ternary_trace_of_fixed α hxFixed).symm.trans x.property

/-- The map induced by an inverter on the moving part. -/
@[no_expose] noncomputable def ternaryMovingInverter [Finite V] (α β : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hβ : β * α = α⁻¹ * β) : ternaryMoving α ≃ₗ[ZMod 2] ternaryMoving α :=
  binaryRestrict (ternaryMoving α) β (fun x => by
    change ternaryTrace α (β x) = 0
    rw [ternary_trace_inverter α β hα hβ, show ternaryTrace α x = 0 from x.property, map_zero])

@[simp]
theorem coe_ternaryMovingInverter_apply [Finite V] (α β : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hβ : β * α = α⁻¹ * β) (x : ternaryMoving α) :
    (ternaryMovingInverter α β hα hβ x : V) = β x := by
  unfold ternaryMovingInverter binaryRestrict
  rfl

/-- Restricting an involution gives an involution. -/
theorem ternaryMovingInverter_sq [Finite V] (α β : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hβ : β * α = α⁻¹ * β) (hβ₂ : β ^ 2 = 1) :
    (ternaryMovingInverter α β hα hβ) ^ 2 = 1 := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  simpa only [pow_two, LinearEquiv.mul_apply, binary_equiv_one_apply,
    coe_ternaryMovingInverter_apply] using congrArg (fun e : V ≃ₗ[ZMod 2] V => e (x : V)) hβ₂

/-- The restriction inverts the induced rotation. -/
theorem ternaryMovingInverter_mul_rotation [Finite V] (α β : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hβ : β * α = α⁻¹ * β) :
    ternaryMovingInverter α β hα hβ * ternaryMovingRotation α hα =
      (ternaryMovingRotation α hα)⁻¹ * ternaryMovingInverter α β hα hβ := by
  let a := ternaryMovingRotation α hα
  have hcube := ternaryMovingRotation_cube α hα
  have hi : a⁻¹ = a ^ 2 := by
    exact (eq_inv_of_mul_eq_one_left (show a ^ 2 * a = 1 by rwa [← pow_succ])).symm
  change ternaryMovingInverter α β hα hβ * a = a⁻¹ * ternaryMovingInverter α β hα hβ
  rw [hi]
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  simpa only [a, pow_two, LinearEquiv.mul_apply, coe_ternaryMovingRotation_apply,
    coe_ternaryMovingInverter_apply] using inverter_apply hα hβ (x : V)

private theorem binary_eq_of_nonzero_of_finrank_le_one [Finite V]
    (hd : Module.finrank (ZMod 2) V ≤ 1) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  obtain ⟨u, hu⟩ := (finrank_le_one_iff (K := ZMod 2) (V := V)).mp hd
  have huniq (v : V) (hv : v ≠ 0) : u = v := by
    obtain ⟨a, ha⟩ := hu v
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with h | h
    · exact (hv (by simpa [h] using ha.symm)).elim
    · simpa [h] using ha
  exact (huniq x hx).symm.trans (huniq y hy)

private theorem ternary_inverter_fixed_of_finrank_le_one [Finite V] (α β : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hβ : β * α = α⁻¹ * β) (hd : Module.finrank (ZMod 2) (ternaryFixed α) ≤ 1)
    {x : V} (hx : x ∈ ternaryFixed α) : β x = x := by
  by_cases hzero : x = 0
  · simp [hzero]
  have hx' := (mem_ternaryFixed_iff α x).mp hx
  have hβx : β x = α (α (β x)) :=
    (congrArg β hx'.symm).trans (inverter_apply hα hβ x)
  have hy : β x ∈ ternaryFixed α := (mem_ternaryFixed_iff α (β x)).mpr
    ((congrArg α hβx).trans (ternary_cube_apply hα (β x)))
  let x' : ternaryFixed α := ⟨x, hx⟩
  let y' : ternaryFixed α := ⟨β x, hy⟩
  have hxn : x' ≠ 0 := fun h => hzero (congrArg Subtype.val h)
  have hyn : y' ≠ 0 := fun h => hzero (β.injective ((congrArg Subtype.val h).trans β.map_zero.symm))
  exact congrArg Subtype.val (binary_eq_of_nonzero_of_finrank_le_one hd hyn hxn)

/-- Two inverters agreeing on the moving part agree everywhere when the fixed
space has dimension at most one. -/
theorem ternaryMovingInverter_eq_iff [Finite V] (α β γ : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hβ : β * α = α⁻¹ * β) (hγ : γ * α = α⁻¹ * γ)
    (hd : Module.finrank (ZMod 2) (ternaryFixed α) ≤ 1) :
    ternaryMovingInverter α β hα hβ = ternaryMovingInverter α γ hα hγ ↔ β = γ := by
  constructor
  · intro h
    apply LinearEquiv.ext
    intro x
    have hx : x ∈ ternaryFixed α ⊔ ternaryMoving α := by
      rw [(ternaryFixed_isCompl_moving α hα).sup_eq_top]
      trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hz' : β z = γ z :=
      congrArg (fun e : ternaryMoving α ≃ₗ[ZMod 2] ternaryMoving α => (e ⟨z, hz⟩ : V)) h
    rw [map_add, map_add, ternary_inverter_fixed_of_finrank_le_one α β hα hβ hd hy,
      ternary_inverter_fixed_of_finrank_le_one α γ hα hγ hd hy, hz']
  · rintro rfl
    rfl

/-- Restriction bounds the number of involutive inverters by the corresponding
number on the moving part when the fixed dimension is at most one. -/
theorem card_binary_inverters_le_moving [Finite V] (α : V ≃ₗ[ZMod 2] V)
    (hα : α ^ 3 = 1) (hd : Module.finrank (ZMod 2) (ternaryFixed α) ≤ 1) :
    Nat.card (BinaryInverters α) ≤ Nat.card (BinaryInverters (ternaryMovingRotation α hα)) := by
  let W := ternaryMoving α
  let : Finite (W ≃ₗ[ZMod 2] W) :=
    Finite.of_injective (fun e : W ≃ₗ[ZMod 2] W => (e : W → W)) DFunLike.coe_injective
  let f (β : BinaryInverters α) : BinaryInverters (ternaryMovingRotation α hα) :=
    ⟨ternaryMovingInverter α β.val hα β.property.2,
      ternaryMovingInverter_sq α β.val hα β.property.2 β.property.1,
      ternaryMovingInverter_mul_rotation α β.val hα β.property.2⟩
  refine Nat.card_le_card_of_injective f (fun β γ h => Subtype.ext ?_)
  exact (ternaryMovingInverter_eq_iff α β.val γ.val hα β.property.2 γ.property.2 hd).mp
    (congrArg Subtype.val h)

end Erdos1160

/-- info: 'Erdos1160.card_binary_inverters_le_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_moving
