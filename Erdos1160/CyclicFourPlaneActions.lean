module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic actions on the ternary plane

An action of a cyclic group of order four is determined by the matrix of a
chosen generator. Counting the matrices whose fourth power is the identity
gives an upper bound on the number of actions.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Four := Multiplicative (ZMod 4)
private abbrev Plane := ZMod 3 × ZMod 3
private abbrev PlaneGroup := Multiplicative Plane

private def first : Plane := (1, 0)
private def second : Plane := (0, 1)

private def applyColumns (c : Plane × Plane) (x : Plane) : Plane :=
  x.1 • c.1 + x.2 • c.2

private def FourthPowerColumns (c : Plane × Plane) : Prop :=
  applyColumns c (applyColumns c (applyColumns c c.1)) = first ∧
    applyColumns c (applyColumns c (applyColumns c c.2)) = second

private instance (c : Plane × Plane) : Decidable (FourthPowerColumns c) := by
  unfold FourthPowerColumns
  infer_instance

private theorem card_fourth_power_columns : Nat.card {c : Plane × Plane // FourthPowerColumns c} = 20 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem linear_map_of_columns (f : Plane →ₗ[ZMod 3] Plane) (x : Plane) :
    f x = applyColumns (f first, f second) x := by
  have hx : x.1 • first + x.2 • second = x := by
    ext <;> simp [first, second]
  rw [applyColumns, ← map_smul, ← map_smul, ← map_add, hx]

/-- There are at most twenty actions of a cyclic group of order four on the ternary plane. -/
theorem card_cyclic_four_ternary_plane_actions_le :
    Nat.card (Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 3 × ZMod 3))) ≤ 20 := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Four)
  have hq4 : q ^ 4 = 1 := by
    have h : ∀ x : Four, x ^ 4 = 1 := by decide +kernel
    exact h q
  let additive (φ : Four →* MulAut PlaneGroup) : Plane →+ Plane :=
    (φ q).toAdditive.toAddMonoidHom
  let linear (φ : Four →* MulAut PlaneGroup) : Plane →ₗ[ZMod 3] Plane :=
    (additive φ).toZModLinearMap 3
  have fourth (φ : Four →* MulAut PlaneGroup) (v : Plane) :
      linear φ (linear φ (linear φ (linear φ v))) = v := by
    have h : (φ q) ^ 4 = 1 := by rw [← map_pow, hq4, map_one]
    have hh : ((φ q) ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact h
    have hv : (φ q) ((φ q) ((φ q) ((φ q) (Multiplicative.ofAdd v)))) =
        Multiplicative.ofAdd v := by
      simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
        congrArg (fun a : MulAut PlaneGroup => a (Multiplicative.ofAdd v)) hh
    exact congrArg Multiplicative.toAdd hv
  let encode (φ : Four →* MulAut PlaneGroup) : {c : Plane × Plane // FourthPowerColumns c} := by
    have hEval (v : Plane) : applyColumns (linear φ first, linear φ second) v = linear φ v :=
      (linear_map_of_columns _ _).symm
    exact ⟨(linear φ first, linear φ second), by
      simp only [FourthPowerColumns, hEval, fourth, and_self]⟩
  rw [← card_fourth_power_columns]
  refine Nat.card_le_card_of_injective encode ?_
  intro φ ψ h
  have hc : (linear φ first, linear φ second) = (linear ψ first, linear ψ second) :=
    congrArg Subtype.val h
  have hlin (v : Plane) : linear φ v = linear ψ v := by
    rw [linear_map_of_columns (linear φ), linear_map_of_columns (linear ψ), hc]
  have hgen : φ q = ψ q :=
    MulEquiv.ext fun x => congrArg Multiplicative.ofAdd (hlin (Multiplicative.toAdd x))
  exact (MonoidHom.eq_iff_eq_on_generator (fun x => hq ▸ Subgroup.mem_top x) φ ψ).mpr hgen

/-- info: 'Erdos1160.card_cyclic_four_ternary_plane_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_cyclic_four_ternary_plane_actions_le

end Erdos1160
