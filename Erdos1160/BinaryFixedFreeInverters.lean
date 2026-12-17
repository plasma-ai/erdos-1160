module

public import Erdos1160.HigmanGaussianExact
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Binary involutions inverting a fixed-point-free rotation

The fixed space of an inverter and its rotated image are complementary.
The fixed space therefore determines the inverter and has half the ambient
dimension. At dimension four, invariant planes are excluded.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Involutions that conjugate a binary linear automorphism to its inverse. -/
abbrev BinaryInverters (α : V ≃ₗ[ZMod 2] V) :=
  {β : V ≃ₗ[ZMod 2] V // β ^ 2 = 1 ∧ β * α = α⁻¹ * β}

private def inverterFixedSpace (β : V ≃ₗ[ZMod 2] V) : Submodule (ZMod 2) V :=
  (β.toLinearMap - LinearMap.id).ker

private theorem mem_inverterFixedSpace_iff {β : V ≃ₗ[ZMod 2] V} {x : V} :
    x ∈ inverterFixedSpace β ↔ β x = x := by
  change β x - x = 0 ↔ β x = x
  exact sub_eq_zero

private theorem add_self_eq_zero_binary (x : V) : x + x = 0 := by
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (R := ZMod 2),
    show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]

private theorem cube_apply (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) (x : V) :
    α (α (α x)) = x := by
  rw [show α ^ 3 = α * (α * α) by rw [pow_succ', pow_two]] at hα
  exact DFunLike.congr_fun hα x

private theorem inverter_apply_rotation {α : V ≃ₗ[ZMod 2] V} (β : BinaryInverters α) (x : V) :
    β.val (α x) = α⁻¹ (β.val x) :=
  DFunLike.congr_fun β.property.2 x

private theorem inverter_apply_self {α : V ≃ₗ[ZMod 2] V} (β : BinaryInverters α) (x : V) :
    β.val (β.val x) = x := by
  have h := β.property.1
  rw [pow_two] at h
  exact DFunLike.congr_fun h x

private theorem trace_eq_zero (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (x : V) :
    x + α x + α (α x) = 0 := by
  apply hfix
  simp only [map_add, cube_apply α hα]
  abel

private theorem fixedSpace_sup_rotation {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (β : BinaryInverters α) :
    inverterFixedSpace β.val ⊔ (inverterFixedSpace β.val).map α.toLinearMap = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, rfl⟩ := α.surjective z
  let u := α x + β.val (α x)
  let w := x + β.val x
  have hu : u ∈ inverterFixedSpace β.val := by
    apply mem_inverterFixedSpace_iff.mpr
    simp only [u, map_add, inverter_apply_self]
    exact add_comm _ _
  have hw : w ∈ inverterFixedSpace β.val := by
    apply mem_inverterFixedSpace_iff.mpr
    simp only [w, map_add, inverter_apply_self]
    exact add_comm _ _
  refine Submodule.mem_sup.mpr ⟨w, hw, α u, ⟨u, hu, rfl⟩, ?_⟩
  have ha : α u = α (α x) + β.val x := by
    dsimp only [u]
    rw [map_add, inverter_apply_rotation]
    exact congrArg (α (α x) + ·) (α.apply_symm_apply (β.val x))
  have hr : x + α (α x) = α x := calc
    x + α (α x) = (x + α (α x)) + (α x + α x) := by
      rw [add_self_eq_zero_binary, add_zero]
    _ = (x + α x + α (α x)) + α x := by abel
    _ = α x := by rw [trace_eq_zero α hα hfix, zero_add]
  rw [ha]
  dsimp only [w]
  calc
    x + β.val x + (α (α x) + β.val x) =
        (x + α (α x)) + (β.val x + β.val x) := by abel
    _ = α x := by rw [add_self_eq_zero_binary, add_zero, hr]

private theorem fixedSpace_disjoint_rotation {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (β : BinaryInverters α) :
    Disjoint (inverterFixedSpace β.val) ((inverterFixedSpace β.val).map α.toLinearMap) := by
  apply Submodule.disjoint_def.mpr
  rintro _ hv ⟨y, hy, rfl⟩
  change α y = 0
  have hxy : α y = α⁻¹ y := calc
    _ = β.val (α y) := (mem_inverterFixedSpace_iff.mp hv).symm
    _ = _ := by rw [inverter_apply_rotation, mem_inverterFixedSpace_iff.mp hy]
  have htwo : α (α y) = y :=
    (congrArg α hxy).trans (α.apply_symm_apply y)
  have hy' : α y = y := by
    have h := cube_apply α hα y
    rwa [htwo] at h
  rw [hfix y hy', map_zero]

private theorem inverterFixedSpace_injective {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) :
    Function.Injective (fun β : BinaryInverters α => inverterFixedSpace β.val) := by
  intro β γ h
  change inverterFixedSpace β.val = inverterFixedSpace γ.val at h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ inverterFixedSpace β.val ⊔ (inverterFixedSpace β.val).map α.toLinearMap := by
    rw [fixedSpace_sup_rotation hα hfix β]
    exact Submodule.mem_top
  obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  have hu' : u ∈ inverterFixedSpace γ.val := h ▸ hu
  have hv' : v ∈ inverterFixedSpace γ.val := h ▸ hv
  change β.val (u + α v) = γ.val (u + α v)
  rw [map_add, map_add, inverter_apply_rotation, inverter_apply_rotation,
    mem_inverterFixedSpace_iff.mp hu, mem_inverterFixedSpace_iff.mp hv,
    mem_inverterFixedSpace_iff.mp hu', mem_inverterFixedSpace_iff.mp hv']

variable [Module.Finite (ZMod 2) V]

private theorem inverterFixedSpace_finrank {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (β : BinaryInverters α) :
    Module.finrank (ZMod 2) V = 2 * Module.finrank (ZMod 2) (inverterFixedSpace β.val) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (inverterFixedSpace β.val)
    ((inverterFixedSpace β.val).map α.toLinearMap)
  rw [fixedSpace_sup_rotation hα hfix β, (fixedSpace_disjoint_rotation hα hfix β).eq_bot,
    finrank_top, finrank_bot, α.finrank_map_eq] at h
  omega

/-- Inverters inject into the half-dimensional subspaces that are moved by
the fixed-point-free rotation. -/
theorem card_binary_inverters_le_moved_subspaces {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) {m : ℕ}
    (hm : 0 < m) (hV : Module.finrank (ZMod 2) V = 2 * m) :
    Nat.card (BinaryInverters α) ≤
      Nat.card {F : Higman.DimSubspace V m // F.val.map α.toLinearMap ≠ F.val} := by
  classical
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.toEquiv.symm
  let _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun F : Submodule (ZMod 2) V => (F : Set V)) SetLike.coe_injective
  let code (β : BinaryInverters α) : {F : Higman.DimSubspace V m // F.val.map α.toLinearMap ≠ F.val} := by
    have hr := inverterFixedSpace_finrank hα hfix β
    refine ⟨⟨inverterFixedSpace β.val, by omega⟩, ?_⟩
    intro he
    have hs := fixedSpace_sup_rotation hα hfix β
    change (inverterFixedSpace β.val).map α.toLinearMap = inverterFixedSpace β.val at he
    rw [he, sup_idem] at hs
    rw [hs, finrank_top] at hr
    omega
  exact Nat.card_le_card_of_injective code (fun β γ h =>
    inverterFixedSpace_injective hα hfix (congrArg (fun F => F.val.val) h))

/-- A fixed-point-free binary rotation in dimension two has at most three
involutive inverters. -/
theorem card_binary_inverters_le_three {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (hV : Module.finrank (ZMod 2) V = 2) :
    Nat.card (BinaryInverters α) ≤ 3 := by
  classical
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.toEquiv.symm
  let _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun F : Submodule (ZMod 2) V => (F : Set V)) SetLike.coe_injective
  calc
    _ ≤ Nat.card {F : Higman.DimSubspace V 1 // F.val.map α.toLinearMap ≠ F.val} :=
      card_binary_inverters_le_moved_subspaces hα hfix (by decide) hV
    _ ≤ Nat.card (Higman.DimSubspace V 1) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 3 := by
      rw [Higman.card_dimSubspace_eq_gaussCard, hV, Higman.gaussCard_one_eq (by decide)]
      decide +kernel

/-- In dimension four, at least five invariant planes leave at most thirty
possible fixed spaces for involutive inverters. -/
theorem card_binary_inverters_le_thirty {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (hV : Module.finrank (ZMod 2) V = 4)
    (hplanes : 5 ≤ Nat.card {F : Higman.DimSubspace V 2 // F.val.map α.toLinearMap = F.val}) :
    Nat.card (BinaryInverters α) ≤ 30 := by
  classical
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.toEquiv.symm
  let _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun F : Submodule (ZMod 2) V => (F : Set V)) SetLike.coe_injective
  let P (F : Higman.DimSubspace V 2) : Prop := F.val.map α.toLinearMap = F.val
  have hsum : Nat.card {F // P F} + Nat.card {F // ¬ P F} = Nat.card (Higman.DimSubspace V 2) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P)
  have hcard : Nat.card (Higman.DimSubspace V 2) = 35 := by
    rw [Higman.card_dimSubspace_eq_gaussCard, hV, Higman.gaussCard_two_eq (by decide)]
    decide +kernel
  have hle := card_binary_inverters_le_moved_subspaces hα hfix (m := 2) (by decide) hV
  change Nat.card (BinaryInverters α) ≤ Nat.card {F // ¬ P F} at hle
  change 5 ≤ Nat.card {F // P F} at hplanes
  omega

end Erdos1160

/-- info: 'Erdos1160.card_binary_inverters_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_three

/-- info: 'Erdos1160.card_binary_inverters_le_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_thirty
