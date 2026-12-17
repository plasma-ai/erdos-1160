module

public import Erdos1160.Order2080SimpleSylow
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors

/-!
# Elements of order four on the 26 Sylow five subgroups
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

private theorem sign_four_cycles_on_twenty_points {X : Type*} [Fintype X] [DecidableEq X]
    (u : Perm X) (hX : Fintype.card X = 26) (hu : u ^ 4 = 1)
    (hfix : Fintype.card (Function.fixedPoints u) = 6)
    (hsq : Fintype.card (Function.fixedPoints ((u ^ 2 : Perm X) : X → X)) = 6) : Perm.sign u = -1 := by
  have hset : (u ^ 2).support = u.support := by
    apply Finset.eq_of_subset_of_card_le (Perm.support_pow_le u 2)
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, hX] at hfix hsq
    omega
  have htype : u.cycleType = Multiset.replicate u.cycleType.card 4 := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, ?_⟩
    intro k hk
    have hdiv := (Perm.dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one hu)
    have hle := Perm.two_le_of_mem_cycleType hk
    have hcases : k = 2 ∨ k = 4 := by
      have hh := Nat.le_of_dvd (by decide : 0 < 4) hdiv
      interval_cases k <;> simp_all
    apply hcases.resolve_left
    intro hn
    obtain ⟨c, v, he, hd, hc, hcard⟩ := Perm.mem_cycleType_iff.mp hk
    have hco : orderOf c = 2 := hc.orderOf.trans (hcard.trans hn)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.support.card by omega)
    have hvx := (Perm.disjoint_iff_eq_or_eq.mp hd x).resolve_left (Perm.mem_support.mp hx)
    have hux : x ∈ u.support := by simpa [he, Perm.mem_support, Perm.mul_apply, hvx] using hx
    have hux2 : x ∈ (u ^ 2).support := hset.symm ▸ hux
    apply Perm.mem_support.mp hux2
    have hc2 : c ^ 2 = 1 := hco ▸ pow_orderOf_eq_one c
    rw [he, hd.commute.mul_pow, hc2, one_mul]
    exact Perm.pow_apply_eq_self_of_apply_eq_self hvx _
  rw [Perm.sign_of_cycleType_eq_replicate (by decide : 0 < 4) htype, hX, hfix]
  decide

theorem order2080_no_four_in_sylow_five_centralizer {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hG : Nat.card G = 2080) (P : Sylow 5 G)
    {u : G} (hu : orderOf u = 4) (huP : u ∈ centralizer (P : Set G)) : False := by
  classical
  let X := Sylow 5 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hX : Fintype.card X = 26 :=
    Nat.card_eq_fintype_card.symm.trans (order2080_card_sylow_five hG)
  have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hsq : orderOf (u ^ 2) = 2 := by rw [orderOf_pow, hu]; decide
  have hfixSq : Fintype.card (Function.fixedPoints ((f u ^ 2 : Perm X) : X → X)) = 6 := by
    rw [← map_pow, ← Nat.card_eq_fintype_card]
    exact order2080_fixed_sylow_five_of_centralizes hG P hsq ((centralizer _).pow_mem huP 2)
  have hpow : f u ^ 4 = 1 := by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]
  have hf5 := card_fixedBy_sylow_modEq_one_of_centralizes P hP huP
  change Nat.card (Function.fixedPoints (f u)) % 5 = 1 % 5 at hf5
  rw [Nat.card_eq_fintype_card] at hf5
  have hpar := Perm.card_compl_support_modEq (σ := f u) (p := 2) (n := 2) hpow
  have hfix : Fintype.card (Function.fixedPoints (f u)) = 6 := by
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, hX] at hf5 hfixSq ⊢
    rw [Finset.card_compl, hX] at hpar
    change (26 - (f u).support.card) % 2 = 26 % 2 at hpar
    have hle := Finset.card_le_card (Perm.support_pow_le (f u) 2)
    omega
  have hs := sign_four_cycles_on_twenty_points (f u) hX hpow hfix hfixSq
  rw [sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f u] at hs
  exact (by decide : (1 : ℤˣ) ≠ -1) hs

end Erdos1160

/-- info: 'Erdos1160.order2080_no_four_in_sylow_five_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2080_no_four_in_sylow_five_centralizer
