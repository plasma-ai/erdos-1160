module

public import Erdos1160.OddSylowCentralizingInvolution
public import Erdos1160.Definitions
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

namespace Erdos1160

/-- An odd prime cannot have exactly twice that prime plus one Sylow subgroups
of prime order in a nonsolvable simple group of even order. -/
theorem false_of_twice_prime_successor_sylow_count {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (hns : ¬ Group.IsSolvable G) (h2 : 2 ∣ Nat.card G)
    (hn : 2 < Nat.card G) (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hr : Nat.card (Sylow p G) = 2 * p + 1) : False := by
  apply false_of_odd_prime_sylow_fixed_test hns h2 hn hP hr (by omega) (by omega)
  intro m hm hmp hmf
  have hlt := Finset.mem_range.mp hm
  have hrem : m % p = 1 := (show m % p = 1 % p from hmp).trans (Nat.mod_eq_of_lt (by omega : 1 < p))
  have hdiv := Nat.mod_add_div m p
  have hsmall : m / p < 2 := by
    by_contra! h
    have he := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 2] at he
    omega
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  change m % 4 = (2 * p + 1) % 4 at hmf
  have hcases (u : ℕ) (h : u < 2) : u = 0 ∨ u = 1 := by omega
  rcases hcases _ hsmall with h | h <;> rw [h,hrem] at hdiv <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hdiv <;> omega

namespace SeedFourteen

private theorem simple_zero_of_twice_prime_sylow {n p a : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hn : 2 < n) (h2 : 2 ∣ n)
    (he : n = p * a) (hna : ¬p ∣ a)
    (ht : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r → r = 2 * p + 1) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hemt : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact p.Prime := ⟨hp⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
      rw [hG] at h
      omega
    have hP (Q : Sylow p G) : Nat.card Q = p :=
      (actual_incidence_conditions 3 hn hG he hna hns Q).1
    let P : Sylow p G := default
    obtain ⟨_,_,hr,hcond⟩ := actual_incidence_conditions 3 hn hG he hna hns P
    exact false_of_twice_prime_successor_sylow_count hp2 hns (hG ▸ h2) (hG ▸ hn) hP (ht _ hr hcond)
  simp [gWith,hemt]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem gWith_order9520_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9520 = 0 :=
  simple_zero_of_twice_prime_sylow (p := 17) (a := 560)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order11100_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11100 = 0 :=
  simple_zero_of_twice_prime_sylow (p := 37) (a := 300)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end SeedFourteen
end Erdos1160
