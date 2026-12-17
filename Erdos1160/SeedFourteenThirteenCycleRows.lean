module

public import Erdos1160.Definitions
public import Erdos1160.RepeatedPrimeCycleNormalizer

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160.SeedFourteen

private theorem simple_zero_of_cycle_test {n p a : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (hna : ¬p ∣ a)
    (ht : ∀ r ∈ a.divisors, 1 < r → r ≡ 1 [MOD p] → ¬ (n / r).Coprime (p - 1) →
      (r = p + 1 → n / r ∣ p * (p - 1)) → let k := (r - 1) / p
      1 < k ∧ r = k * p + 1 ∧ ¬(n / r) * 2 ∣ p ^ k * k.factorial * (p - 1)) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hemt : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    apply false_of_repeated_sylow_normalizer_test hp hn he hna ht G hG
    intro hv
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
    have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
    rw [hG] at h
    omega
  simp [gWith,hemt]

set_option maxRecDepth 8192

theorem gWith_order8424_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 8424 = 0 :=
  simple_zero_of_cycle_test (p := 13) (a := 648)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order12636_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 12636 = 0 :=
  simple_zero_of_cycle_test (p := 13) (a := 972)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFourteen
