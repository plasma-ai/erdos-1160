module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Cycle types of square scalars on the nonzero field elements
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- In a free action of a cyclic group, every cycle of the generator
has its full order. -/
theorem cycleType_of_free_powers {X : Type*} [Fintype X] [DecidableEq X] (s : Perm X)
    {m d : ℕ} (hm : orderOf s = m) (hm1 : 1 < m) (hX : Fintype.card X = d * m)
    (hfree : ∀ n (x : X), (s ^ n) x = x → m ∣ n) : s.cycleType = Multiset.replicate d m := by
  classical
  have hfull : s.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    apply Perm.mem_support.mpr
    intro hx
    have hd := hfree 1 x (by simpa using hx)
    exact (Nat.ne_of_gt hm1) (Nat.dvd_one.mp hd)
  have hsame (n : ℕ) (hn : n ∈ s.cycleType) : n = m := by
    have hnm := hm ▸ Perm.dvd_of_mem_cycleType hn
    rw [Perm.cycleType_def] at hn
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hn
    have hc' : c ∈ s.cycleFactorsFinset := hc
    have hcC := (Perm.mem_cycleFactorsFinset_iff.mp hc').1
    obtain ⟨x, hx⟩ := hcC.nonempty_support
    have hfix : (s ^ c.support.card) x = x := by
      rw [← s.cycleOf_pow_apply_self x, ← Perm.cycle_is_cycleOf hx hc', ← hcC.orderOf,
        pow_orderOf_eq_one, Perm.one_apply]
    exact Nat.dvd_antisymm hnm (hfree _ x hfix)
  have htype : s.cycleType = Multiset.replicate s.cycleType.card m :=
    Multiset.eq_replicate.mpr ⟨rfl, hsame⟩
  have hsum := s.sum_cycleType
  nth_rw 1 [htype] at hsum
  rw [Multiset.sum_replicate, smul_eq_mul, hfull, Finset.card_univ, hX] at hsum
  have hcard := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hsum
  simpa only [hcard] using htype

/-- The regular permutation representation sends an element of order `m`
to a permutation consisting of one `m`-cycle per coset. -/
theorem cycleType_regular_mul {K : Type*} [Group K] [Fintype K] [DecidableEq K] (a : K)
    {m d : ℕ} (hm : orderOf a = m) (hm1 : 1 < m) (hK : Fintype.card K = d * m) :
    (MulAction.toPermHom K K a).cycleType = Multiset.replicate d m := by
  let z := MulAction.toPermHom K K
  have hz : Function.Injective z := fun x y h => by simpa [z] using congrArg (fun f : Perm K => f 1) h
  apply cycleType_of_free_powers (z a) ((orderOf_injective z hz a).trans hm) hm1 hK
  intro n x hx
  rw [← map_pow] at hx
  change a ^ n * x = x at hx
  have he : a ^ n = 1 := mul_right_cancel (hx.trans (one_mul x).symm)
  exact hm ▸ orderOf_dvd_of_pow_eq_one he

/-- The order of a generator of the square-scalar permutations is read
from the parity of the multiplicative group order. -/
theorem exists_square_generator_order (F : Type*) [Field F] [Finite F] :
    ∃ t : Fˣ, Function.Surjective (fun j : ℤ => t ^ j) ∧
      orderOf (t ^ 2) = (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
  obtain ⟨t, ht⟩ := exists_zpow_surjective Fˣ
  refine ⟨t, ht, ?_⟩
  have hord : orderOf t = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers ht
  rw [orderOf_pow, hord, Nat.card_units]

end Erdos1160
