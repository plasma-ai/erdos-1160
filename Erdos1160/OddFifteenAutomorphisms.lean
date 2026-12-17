module

public import Erdos1160.OrderThreeHundredTwentyCentralizer
import all Erdos1160.OrderThreeHundredTwentyCentralizer
public import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.DihedralBinaryKernelCount

/-!
# Automorphisms of finite two-groups

The fixed subgroup of an automorphism of order five has index at least
sixteen. The orbits outside it have size five, so the index is a power
of two congruent to one modulo five.
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem card_fixed_order_five_mulAut_le {N : Type*} [Group N] [Finite N]
    {k : ℕ} (hN : Nat.card N = 2 ^ k) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card {x : N // a x = x} ≤ 2 ^ (k - 4) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := Subgroup.zpowers a
  let F := orderFiveFixedSubgroup a
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  have hNp : IsPGroup 2 N := IsPGroup.of_card hN
  have hproper : F ≠ ⊤ := by
    intro hF
    have he : a = 1 := MulEquiv.ext fun x => (mem_orderFiveFixedSubgroup_iff a x).mp
      (show x ∈ F from hF.symm ▸ Subgroup.mem_top _)
    simp [he] at ha
  have hlt : Nat.card F < Nat.card N := lt_of_not_ge fun h => hproper (F.eq_top_of_le_card h)
  obtain ⟨j, hj⟩ := (hNp.to_subgroup F).exists_card_eq
  have hmod := hA.card_modEq_card_fixedPoints N
  change Nat.card N % 5 = Nat.card F % 5 at hmod
  rw [hN, hj] at hlt hmod
  have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt
  have hcong : 2 ^ (k - j) ≡ 1 [MOD 5] := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right j)
    rw [← pow_add, Nat.add_sub_of_le hjk.le, mul_one]
    exact hmod
  have hgap : j ≤ k - 4 := by
    by_contra! h
    rcases (show k - j = 1 ∨ k - j = 2 ∨ k - j = 3 by omega) with e | e | e <;>
      rw [e] at hcong <;> revert hcong <;> decide
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x => mem_orderFiveFixedSubgroup_iff a x))]
  change Nat.card F ≤ _
  rw [hj]
  exact Nat.pow_le_pow_right (by decide) hgap

namespace OddFifteen

/-- Uniform Sylow bounds for kernels of order at most 16384. -/
theorem sylow_bound {N : Type} [Group N] [Finite N] {n p : ℕ}
    (hN : Nat.card N = 2 ^ n) (hn : n ≤ 14) (hp : p = 3 ∨ p = 5)
    [Fact p.Prime] (S : Sylow p (MulAut N)) :
    Nat.card S ≤ if p = 3 then 3 ^ 9 else 5 ^ 3 := by
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hd := (rank_le_of_card_two_pow N hN).trans hn
  have hp' : p.Prime := Fact.out
  refine (Nat.le_of_dvd (pow_pos hp'.pos _)
    (card_sylow_mulAut_dvd_gl_prime_part hp2 hP S)).trans ?_
  generalize Group.rank N = d at hd ⊢
  rcases hp with rfl | rfl <;> interval_cases d <;> decide +kernel

end OddFifteen
end Erdos1160

/-- info: 'Erdos1160.card_fixed_order_five_mulAut_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_order_five_mulAut_le
