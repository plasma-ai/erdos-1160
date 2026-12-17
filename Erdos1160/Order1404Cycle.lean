module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The marked thirteen-cycles on twenty-seven points
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- The permutation group for the degree-twenty-seven Sylow action. -/
abbrev Order1404Ambient := Perm (Fin 27)

/-- A standard pair of thirteen-cycles fixing the last point. -/
def order1404Cycle : Order1404Ambient := Fin.cycleRange 25 * Equiv.swap 12 25

/-- The standard permutation has order thirteen. -/
theorem order1404Cycle_order : orderOf order1404Cycle = 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- The last point is the unique fixed point of the standard permutation. -/
theorem order1404Cycle_fixed (x : Fin 27) : order1404Cycle x = x ↔ x = 26 := by
  have h : ∀ y : Fin 27, order1404Cycle y = y ↔ y = 26 := by decide +kernel
  exact h x

/-- Any order-thirteen permutation with one fixed point has two thirteen-cycles. -/
theorem cycleType_order_thirteen_unique_fixed (z : Order1404Ambient)
    (hz : orderOf z = 13) (a : Fin 27) (hfix : ∀ x, z x = x ↔ x = a) :
    z.cycleType = Multiset.replicate 2 13 := by
  have hpart (n : ℕ) (hn : n ∈ z.cycleType) : n = 13 := by
    have hd : n ∣ 13 := hz ▸ Perm.dvd_of_mem_cycleType hn
    exact ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd).resolve_left
      (Perm.one_lt_of_mem_cycleType hn).ne'
  have hrep := Multiset.eq_replicate_card.mpr hpart
  have hc : Nat.card (Function.fixedPoints z) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨a, (hfix a).mpr rfl⟩, fun x => Subtype.ext ?_⟩
    exact (hfix x.val).mp x.property
  have hsum : z.cycleType.sum = z.cycleType.card * 13 := by
    calc
      _ = (Multiset.replicate z.cycleType.card 13).sum := congrArg Multiset.sum hrep
      _ = _ := by simp [Multiset.sum_replicate]
  have h := Perm.card_fixedPoints z
  rw [← Nat.card_eq_fintype_card, hc, Fintype.card_fin, hsum] at h
  have ht : z.cycleType.card = 2 := by omega
  simpa only [ht] using hrep

/-- The cycle type of the standard permutation. -/
theorem order1404Cycle_cycleType : order1404Cycle.cycleType = Multiset.replicate 2 13 :=
  cycleType_order_thirteen_unique_fixed order1404Cycle order1404Cycle_order 26 order1404Cycle_fixed

private theorem sameCycle_order1404Cycle_iff_fin (a b : Fin 27) :
    order1404Cycle.SameCycle a b ↔ ∃ k : Fin 13, (order1404Cycle ^ k.val) a = b := by
  constructor
  · rintro ⟨n, hn⟩
    have h0 : 0 ≤ n % (13 : ℤ) := Int.emod_nonneg _ (by decide)
    have hlt : n % (13 : ℤ) < 13 := Int.emod_lt_of_pos _ (by decide)
    let k : Fin 13 := ⟨(n % 13).toNat, by omega⟩
    have hk : (k.val : ℤ) = n % 13 := Int.toNat_of_nonneg h0
    have h13 : order1404Cycle ^ (13 : ℕ) = 1 := by
      rw [← order1404Cycle_order, pow_orderOf_eq_one]
    have hpow : order1404Cycle ^ k.val = order1404Cycle ^ n := by
      rw [← zpow_natCast, hk]
      exact (zpow_eq_zpow_emod' n h13).symm
    exact ⟨k, hpow.symm ▸ hn⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.val, by simpa only [zpow_natCast] using hk⟩

/-- The first thirteen points form one cycle of the marked permutation. -/
theorem order1404Cycle_sameCycle_zero (x : Fin 27) :
    order1404Cycle.SameCycle 0 x ↔ x.val < 13 := by
  rw [sameCycle_order1404Cycle_iff_fin]
  have h : ∀ y : Fin 27, (∃ k : Fin 13, (order1404Cycle ^ k.val) 0 = y) ↔ y.val < 13 := by
    decide +kernel
  exact h x

/-- The next thirteen points form the other cycle of the marked permutation. -/
theorem order1404Cycle_sameCycle_thirteen (x : Fin 27) :
    order1404Cycle.SameCycle 13 x ↔ 13 ≤ x.val ∧ x.val < 26 := by
  rw [sameCycle_order1404Cycle_iff_fin]
  have h : ∀ y : Fin 27, (∃ k : Fin 13, (order1404Cycle ^ k.val) 13 = y) ↔
      13 ≤ y.val ∧ y.val < 26 := by decide +kernel
  exact h x

/-- The standard marked subgroup of order thirteen. -/
def order1404CycleSubgroup : Subgroup Order1404Ambient := Subgroup.zpowers order1404Cycle

end Erdos1160
