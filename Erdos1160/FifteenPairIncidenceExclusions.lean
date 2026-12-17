module

public import Erdos1160.PrimeSylowNormalizerIncidence

/-! # Further simple-order exclusions from two Sylow normalizer incidences -/

@[expose] public section

open Finset
open scoped IsMulCommutative

namespace Erdos1160.SeedFifteen

private abbrev PairIncidenceTest (n p q cutoff : ℕ) :=
  ∀ r ∈ (n/p).divisors, primeSylowIncidenceConditions cutoff n p r →
    ∀ s ∈ (n/q).divisors, primeSylowIncidenceConditions cutoff n q s →
      p ∣ n/s ∧ ∀ c ∈ (n/s/p).divisors, c ≡ 1 [MOD p] →
        ∀ d ∈ (n/r/q).divisors, d ≡ 1 [MOD q] → n/s*d ≠ n/r*c

private theorem simple_zero_of_pair_incidence {n p q cutoff : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : 2 < n) (heven : 2 ∣ n)
    (hpn : n = p*(n/p)) (hqn : n = q*(n/q))
    (hpa : ¬ p ∣ n/p) (hqb : ¬ q ∣ n/q) (hcop : p.Coprime (q-1))
    (ht : PairIncidenceTest n p q cutoff) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hprime : n.Prime := hG ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hprime).mp heven with h | h <;> omega
  exact false_of_prime_sylow_incidence_test cutoff hn hp hq hpn hqn hpa hqb hcop
    ht G hG hns

/-- Orders excluded by the simultaneous incidence certificates. -/
def pairIncidenceExcludedOrders : Finset ℕ := {17920, 21120, 22176, 26208, 27360, 28860, 32016}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Each listed order has no simple groups. -/
theorem simple_zero_of_mem_pairIncidenceExcludedOrders {n : ℕ} (hn : n ∈ pairIncidenceExcludedOrders) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  simp only [pairIncidenceExcludedOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact simple_zero_of_pair_incidence (p := 5) (q := 7) (cutoff := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact simple_zero_of_pair_incidence (p := 3) (q := 11) (cutoff := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact simple_zero_of_pair_incidence (p := 7) (q := 11) (cutoff := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact simple_zero_of_pair_incidence (p := 7) (q := 13) (cutoff := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact simple_zero_of_pair_incidence (p := 5) (q := 19) (cutoff := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact simple_zero_of_pair_incidence (p := 5) (q := 13) (cutoff := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact simple_zero_of_pair_incidence (p := 3) (q := 23) (cutoff := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.simple_zero_of_mem_pairIncidenceExcludedOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.simple_zero_of_mem_pairIncidenceExcludedOrders
