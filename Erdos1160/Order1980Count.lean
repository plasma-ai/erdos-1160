module

public import Erdos1160.Order1980ExtensionCount

import Erdos1160.Order1980Simple
import Erdos1160.Order1980SylowEleven
import all Erdos1160.OrderThreeHundredSixtySolvableNormal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# Nonsolvable groups of order 1980

The Sylow eleven argument and the exclusion of the simple case give a
nontrivial solvable normal subgroup. Its normal prime-power kernel has
order three or eleven, since the other possible quotients are solvable.
-/

@[expose] public section

namespace Erdos1160

private theorem order1980_prime_power_kernel_cases {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hd : p ^ r ∣ 1980) : p ^ r = 3 ∨ p ^ r = 11 ∨
      1980 / p ^ r = 990 ∨ 1980 / p ^ r = 495 ∨ 1980 / p ^ r = 396 ∨ 1980 / p ^ r = 220 := by
  have hFactors : (1980 : ℕ).primeFactors = {2, 3, 5, 11} := by decide +kernel
  have hmem := hp.mem_primeFactors ((dvd_pow_self p hr.ne').trans hd) (by decide)
  rw [hFactors] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hbound := (hp.pow_dvd_iff_le_factorization (by decide : 1980 ≠ 0)).mp hd
  rcases hmem with rfl | rfl | rfl | rfl
  · rw [show (1980 : ℕ).factorization 2 = 2 by decide +kernel] at hbound
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> decide +kernel
  · rw [show (1980 : ℕ).factorization 3 = 2 by decide +kernel] at hbound
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> decide +kernel
  · rw [show (1980 : ℕ).factorization 5 = 1 by decide +kernel] at hbound
    have he : r = 1 := by omega
    subst r
    decide +kernel
  · rw [show (1980 : ℕ).factorization 11 = 1 by decide +kernel] at hbound
    have he : r = 1 := by omega
    subst r
    decide +kernel

private theorem order1980_nonsolvable_normal_prime_cover (G : FiniteGrp.{0})
    (hG : Nat.card G = 1980) (hns : ¬ Group.IsSolvable G) :
    HasNormalPrime 3 G ∨ HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hex : ∃ K : Subgroup G, K.Normal ∧ Group.IsSolvable K ∧ K ≠ ⊥ := by
    by_contra h
    apply order1980_not_simple hG
    apply order1980_radical_free_isSimpleGroup hG
    intro N hN hs
    by_contra hn
    exact h ⟨N, hN, hs, hn⟩
  obtain ⟨K, hKn, hKs, hK⟩ := hex
  let : K.Normal := hKn
  let : Group.IsSolvable K := hKs
  obtain ⟨N, p, r, hN, hp, hr, hcard, _⟩ :=
    exists_normal_prime_exponent_of_nontrivial_solvable_normal K hK
  have hd : p ^ r ∣ 1980 := hcard ▸ hG ▸ N.card_subgroup_dvd_card
  rcases order1980_prime_power_kernel_cases hp hr hd with h3 | h11 | hq
  · exact Or.inl ⟨N, hN, hcard.trans h3⟩
  · exact Or.inr ⟨N, hN, hcard.trans h11⟩
  · let : N.Normal := hN
    let : Fact p.Prime := ⟨hp⟩
    let : Group.IsNilpotent N := (IsPGroup.of_card hcard).isNilpotent
    have hi : Nat.card (G ⧸ N) = 1980 / p ^ r := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hcard]
    let : Group.IsSolvable (G ⧸ N) := order1980_small_quotient_solvable (by rwa [hi])
    exact (hns (Group.isSolvable_of_subgroup_quotient N)).elim

/-- There are at most 99,540 nonsolvable isomorphism classes of order 1980. -/
theorem gWith_order1980_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 1980 ≤ 99540 :=
  gWith_order1980_nonsolvable_le_of_normal_prime_cover order1980_nonsolvable_normal_prime_cover

end Erdos1160

/--
info: 'Erdos1160.gWith_order1980_nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1980_nonsolvable_le
