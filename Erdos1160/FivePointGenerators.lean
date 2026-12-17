module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.IndexNormal

/-!
# Generating pairs on five points

An adjacent swap and a five-cycle generate the symmetric group. A
double swap and the same five-cycle generate the alternating group,
since their product has order three.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem finRotate_five_pow : finRotate 5 ^ 5 = 1 := by
  decide +kernel

/-- The symmetric group on five points has a generating pair whose first
element has order two and whose second element has fifth power one. -/
theorem exists_generators_symmetric_five_with_order_two_and_fifth_power :
    ∃ q : Fin 2 → Perm (Fin 5), Subgroup.closure (Set.range q) = ⊤ ∧
      orderOf (q 0) = 2 ∧ q 1 ^ 5 = 1 := by
  let z := finRotate 5
  refine ⟨![swap 0 (z 0), z], ?_, ?_, finRotate_five_pow⟩
  · rw [Matrix.range_cons_cons_empty, Set.pair_comm]
    exact Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by decide))
      (support_finRotate_of_le (by decide)) 0
  · change orderOf (swap 0 (z 0)) = 2
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime
    · rw [pow_two, swap_mul_self]
    · decide +kernel

/-- The alternating group on five points has a generating pair whose first
element has order two and whose second element has fifth power one. -/
theorem exists_generators_alternating_five_with_order_two_and_fifth_power :
    ∃ q : Fin 2 → alternatingGroup (Fin 5), Subgroup.closure (Set.range q) = ⊤ ∧
      orderOf (q 0) = 2 ∧ q 1 ^ 5 = 1 := by
  let A := alternatingGroup (Fin 5)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  let x : A := ⟨swap 0 1 * swap 2 3, by
    apply Perm.mem_alternatingGroup.mpr
    rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    decide⟩
  let z : A := ⟨finRotate 5, Perm.mem_alternatingGroup.mpr (by rw [sign_finRotate]; decide)⟩
  let q : Fin 2 → A := ![x, z]
  have hxpow : x ^ 2 = 1 := Subtype.ext (by decide +kernel)
  have hzpow : z ^ 5 = 1 := Subtype.ext finRotate_five_pow
  have hx : orderOf x = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime hxpow (fun h =>
      (by decide +kernel : (swap (0 : Fin 5) 1 * swap 2 3 : Perm (Fin 5)) ≠ 1)
        (congrArg Subtype.val h))
  refine ⟨q, ?_, hx, hzpow⟩
  let H := Subgroup.closure (Set.range q)
  have hxH : x ∈ H := Subgroup.subset_closure ⟨0, rfl⟩
  have hzH : z ∈ H := Subgroup.subset_closure ⟨1, rfl⟩
  have hxzH : x * z ∈ H := H.mul_mem hxH hzH
  have hz : orderOf z = 5 := by
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact orderOf_eq_prime hzpow (fun h =>
      (by decide +kernel : finRotate 5 ≠ 1) (congrArg Subtype.val h))
  have hxz : orderOf (x * z) = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · apply Subtype.ext
      decide +kernel
    · intro h
      exact (by decide +kernel : (swap (0 : Fin 5) 1 * swap 2 3 : Perm (Fin 5)) *
        finRotate 5 ≠ 1) (congrArg Subtype.val h)
  have h2 : 2 ∣ Nat.card H := hx ▸ H.orderOf_dvd_natCard hxH
  have h3 : 3 ∣ Nat.card H := hxz ▸ H.orderOf_dvd_natCard hxzH
  have h5 := H.orderOf_dvd_natCard hzH
  rw [hz] at h5
  have h6 : 6 ∣ Nat.card H :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 : 30 ∣ Nat.card H :=
    (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5
  have hsize : 30 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h30
  have hA : Nat.card A = 60 := by
    change Nat.card (alternatingGroup (Fin 5)) = 60
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hile : H.index ≤ 2 := by
    have h := Nat.mul_le_mul_right H.index hsize
    rw [H.card_mul_index, hA] at h
    omega
  change H = ⊤
  by_contra htop
  have hine : H.index ≠ 1 := fun h => htop (Subgroup.index_eq_one.mp h)
  have hi : H.index = 2 := by
    have hpos := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
    omega
  let : H.Normal := Subgroup.normal_of_index_eq_two hi
  rcases Subgroup.Normal.eq_bot_or_eq_top H with hbot | htop'
  · rw [hbot, Subgroup.card_bot] at hsize
    omega
  · exact htop htop'

/-- The symmetric group on five points has a generating pair whose second
element has fifth power one. -/
theorem exists_generators_symmetric_five_with_fifth_power :
    ∃ q : Fin 2 → Perm (Fin 5), Subgroup.closure (Set.range q) = ⊤ ∧ q 1 ^ 5 = 1 := by
  obtain ⟨q, hclosure, _, hfifth⟩ := exists_generators_symmetric_five_with_order_two_and_fifth_power
  exact ⟨q, hclosure, hfifth⟩

/-- The alternating group on five points has a generating pair whose second
element has fifth power one. -/
theorem exists_generators_alternating_five_with_fifth_power :
    ∃ q : Fin 2 → alternatingGroup (Fin 5), Subgroup.closure (Set.range q) = ⊤ ∧
      q 1 ^ 5 = 1 := by
  obtain ⟨q, hclosure, _, hfifth⟩ := exists_generators_alternating_five_with_order_two_and_fifth_power
  exact ⟨q, hclosure, hfifth⟩

end Erdos1160

/-- info: 'Erdos1160.exists_generators_symmetric_five_with_order_two_and_fifth_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_symmetric_five_with_order_two_and_fifth_power

/-- info: 'Erdos1160.exists_generators_alternating_five_with_order_two_and_fifth_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_alternating_five_with_order_two_and_fifth_power

/-- info: 'Erdos1160.exists_generators_symmetric_five_with_fifth_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_symmetric_five_with_fifth_power

/-- info: 'Erdos1160.exists_generators_alternating_five_with_fifth_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generators_alternating_five_with_fifth_power
