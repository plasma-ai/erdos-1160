module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Odd inverters for seven-cycles on eight letters

The reversal of a seven-cycle is a product of three transpositions.
Transfer this reversal to any subgroup of order seven.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private def sevenCycle : Perm (Fin 8) := Fin.cycleRange 6

private def sevenReversal : Perm (Fin 8) := swap 1 6 * swap 2 5 * swap 3 4

private theorem sevenCycle_order : orderOf sevenCycle = 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem sevenReversal_conj : sevenReversal * sevenCycle * sevenReversal⁻¹ = sevenCycle⁻¹ := by
  apply Perm.ext
  decide +kernel

private theorem sevenReversal_sign : Perm.sign sevenReversal = -1 := by
  rw [sevenReversal, map_mul, map_mul,
    Perm.sign_swap (by decide : (1 : Fin 8) ≠ 6),
    Perm.sign_swap (by decide : (2 : Fin 8) ≠ 5),
    Perm.sign_swap (by decide : (3 : Fin 8) ≠ 4)]
  simp

private theorem cycleType_order_seven (x : Perm (Fin 8)) (hx : orderOf x = 7) : x.cycleType = {7} := by
  have hcycle := Perm.isCycle_of_prime_order' (σ := x) (hx.symm ▸ Nat.prime_seven) (by
    rw [hx, Fintype.card_fin]
    decide)
  rw [hcycle.cycleType, ← hcycle.orderOf, hx]

/-- The normalizer of an order-seven subgroup on eight letters contains an odd permutation. -/
theorem exists_odd_mem_normalizer_order_seven_perm_eight (C : Subgroup (Perm (Fin 8)))
    (hC : Nat.card C = 7) : ∃ r : Perm (Fin 8), r ∈ Subgroup.normalizer (C : Set (Perm (Fin 8))) ∧
      Perm.sign r = -1 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Perm (Fin 8)) = 7 := (Subgroup.orderOf_coe x).trans hx
  have hgen : Subgroup.zpowers (x : Perm (Fin 8)) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property) <| by
      rw [Nat.card_zpowers, hx', hC]
  have hconj : IsConj sevenCycle (x : Perm (Fin 8)) := Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_seven sevenCycle sevenCycle_order).trans (cycleType_order_seven _ hx').symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hu' : (MulAut.conj u) sevenCycle = (x : Perm (Fin 8)) := hu
  let r := (MulAut.conj u) sevenReversal
  have hrx : r * (x : Perm (Fin 8)) * r⁻¹ = (x : Perm (Fin 8))⁻¹ := by
    simpa only [map_mul, map_inv, r, hu'] using congrArg (MulAut.conj u) sevenReversal_conj
  refine ⟨r, ?_, ?_⟩
  · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [← hgen, MonoidHom.map_zpowers]
    change Subgroup.zpowers (r * (x : Perm (Fin 8)) * r⁻¹) = Subgroup.zpowers (x : Perm (Fin 8))
    rw [hrx, Subgroup.zpowers_inv]
  · simp [r, MulAut.conj_apply, sevenReversal_sign, mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.exists_odd_mem_normalizer_order_seven_perm_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_mem_normalizer_order_seven_perm_eight
