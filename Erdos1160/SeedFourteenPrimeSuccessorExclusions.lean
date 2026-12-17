module

public import Erdos1160.EvenPrimeSuccessorSylowNormalizer
public import Erdos1160.Definitions
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

private theorem prime_successor_zero_of_certificate {n p a : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hfac : (p + 1).factorial.factorization p = 1)
    (ht : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r → r = p + 1)
    (hbad : ¬ (n / (p + 1)) * 2 ∣ p * (p - 1)) :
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
    let P : Sylow p G := default
    obtain ⟨hP,hN,hr,hcond⟩ := actual_incidence_conditions 3 hn hG he hna hns P
    have hc := ht _ hr hcond
    apply hbad
    rw [← hc,← hN]
    exact two_mul_normalizer_dvd_of_prime_successor P hP hc (hG ▸ hn) hfac
  simp [gWith,hemt]

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem gWith_order9920_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9920 = 0 :=
  prime_successor_zero_of_certificate (p := 31) (a := 320) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem gWith_order11448_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 11448 = 0 :=
  prime_successor_zero_of_certificate (p := 53) (a := 216) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem gWith_order12144_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 12144 = 0 :=
  prime_successor_zero_of_certificate (p := 23) (a := 528) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem gWith_order13776_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 13776 = 0 :=
  prime_successor_zero_of_certificate (p := 41) (a := 336) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem gWith_order13944_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 13944 = 0 :=
  prime_successor_zero_of_certificate (p := 83) (a := 168) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

end Erdos1160.SeedFourteen
