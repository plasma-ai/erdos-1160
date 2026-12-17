module

public import Erdos1160.SolvableChiefFactorRecurrence

import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order1512Sylow
import Erdos1160.SolvableChiefFactor

/-!
# Solvable normal subgroups at order 1512

A chief factor inside a solvable normal subgroup has order three or nine
when the ambient group is nonsolvable.
-/

@[expose] public section

namespace Erdos1160

private theorem isSolvable_of_card_order378 (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 378) : Group.IsSolvable Q := by
  have htest : ∀ d : Fin 55, (d : ℕ) ∣ 54 → (d : ℕ) ≡ 1 [MOD 7] → (d : ℕ) = 1 := by
    decide +kernel
  have hcount (d : ℕ) (hd : d ∣ 54) (hm : d ≡ 1 [MOD 7]) : d = 1 :=
    htest ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
  obtain ⟨N, hnormal, hN⟩ :=
    exists_normal_prime_of_unique_sylow_count Nat.prime_seven (by decide) hcount hQ
  let : N.Normal := hnormal
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : IsMulCommutative N := (isCyclic_of_prime_card hN).isMulCommutative
  let : Group.IsSolvable (Q ⧸ N) :=
    isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (Q ⧸ N)) (by
      change (Nat.card (Q ⧸ N)).primeFactors.card ≤ 2
      rw [← N.index_eq_card, N.index_eq_card_div, hQ, hN]
      decide +kernel)
  exact Group.isSolvable_of_subgroup_quotient N

private theorem prime_power_cases_of_divides_order1512 {p r : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hd : p ^ r ∣ 1512) :
    (p = 2 ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨
      (p = 3 ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨ (p = 7 ∧ r = 1) := by
  have hpd : p ∣ 1512 := (pow_one p ▸ pow_dvd_pow p (show 1 ≤ r by omega)).trans hd
  have hfactor : p ∣ 2 ^ 3 * 3 ^ 3 * 7 := hpd
  have heq {q : ℕ} (hq : q.Prime) (hdq : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp hdq).resolve_left hp.ne_one
  rcases hp.dvd_mul.mp hfactor with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have hp2 := heq Nat.prime_two (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 4 ≤ r := fun hl =>
        (by decide : ¬ 2 ^ 4 ∣ 1512) ((pow_dvd_pow 2 hl).trans hd)
      exact Or.inl ⟨rfl, by omega⟩
    · have hp3 := heq Nat.prime_three (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 4 ≤ r := fun hl =>
        (by decide : ¬ 3 ^ 4 ∣ 1512) ((pow_dvd_pow 3 hl).trans hd)
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · have hp7 := heq Nat.prime_seven h
    subst p
    have hl : ¬ 2 ≤ r := fun hl =>
      (by decide : ¬ 7 ^ 2 ∣ 1512) ((pow_dvd_pow 7 hl).trans hd)
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)

/-- A nonsolvable group of order 1512 with a nontrivial solvable normal subgroup
has a chief factor of order three or nine at the bottom of a chief series. -/
theorem order1512_solvable_normal_chief_factor_cases (G : FiniteGrp.{0})
    (hG : Nat.card G = 1512) (hns : ¬ Group.IsSolvable G) (K : Subgroup G)
    [K.Normal] [Group.IsSolvable K] (hK : K ≠ ⊥) :
    HasElementaryChiefFactorWithQuotient (fun _ => True) 3 1 504 G ∨
      HasElementaryChiefFactorWithQuotient (fun _ => True) 3 2 168 G := by
  obtain ⟨N, p, r, hN, hNK, _, hmin, hp, hr, hcard, he⟩ :=
    exists_minimal_normal_elementary_abelian K hK
  let : N.Normal := hN
  let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hNK) (Subgroup.inclusion_injective hNK)
  have hnsQ : ¬ Group.IsSolvable (G ⧸ N) := by
    intro h
    let : Group.IsSolvable (G ⧸ N) := h
    exact hns (Group.isSolvable_of_subgroup_quotient N)
  have hquot (n : ℕ) (hn : Nat.card N = n) : Nat.card (G ⧸ N) = 1512 / n := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hn]
  have htwo (n : ℕ) (hn : Nat.card N = n) (htwo : (1512 / n).primeFactors.card ≤ 2) : False :=
    hnsQ (isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ N)) ((hquot n hn).symm ▸ htwo))
  have hd : p ^ r ∣ 1512 := hcard ▸ hG ▸ N.card_subgroup_dvd_card
  rcases prime_power_cases_of_divides_order1512 hp hr hd with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact (hnsQ (isSolvable_of_card_order756 (hquot 2 hcard))).elim
  · exact (hnsQ (isSolvable_of_card_order378 (FiniteGrp.of (G ⧸ N)) (hquot 4 hcard))).elim
  · exact (htwo 8 hcard (by decide +kernel)).elim
  · exact Or.inl ⟨N, hN, hquot 3 hcard, trivial, he, hmin⟩
  · exact Or.inr ⟨N, hN, hquot 9 hcard, trivial, he, hmin⟩
  · exact (htwo 27 hcard (by decide +kernel)).elim
  · exact (htwo 7 hcard (by decide +kernel)).elim

end Erdos1160

/--
info: 'Erdos1160.order1512_solvable_normal_chief_factor_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1512_solvable_normal_chief_factor_cases
