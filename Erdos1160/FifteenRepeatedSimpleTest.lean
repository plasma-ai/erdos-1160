module

public import Erdos1160.RepeatedPrimeCycleNormalizer
public import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFifteen

def FullRepeatedTest (p n : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors (n/p), 1 < r → r ≡ 1 [MOD p] →
    ¬ (n/r).Coprime (p-1) → (r = p+1 → n/r ∣ p*(p-1)) →
    let k := (r-1)/p
    1 < k ∧ r = k*p+1 ∧ ¬ (n/r)*2 ∣ p^k * k.factorial * (p-1)

instance fullRepeatedTestDecidable (p n : ℕ) : Decidable (FullRepeatedTest p n) := by unfold FullRepeatedTest; infer_instance

theorem simple_zero_of_repeated {n p : ℕ} (hp : p.Prime) (hn : 2 < n) (heven : 2 ∣ n)
    (hd : n = p * (n/p)) (hpow : ¬ p ∣ n/p) (h : FullRepeatedTest p n) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,⟨hg,hi⟩,rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hprime : n.Prime := hg ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hprime).mp heven with h | h <;> omega
  apply false_of_repeated_sylow_normalizer_test hp hn hd hpow _ G hg hns
  intro r hr
  exact h r (socleFactoredDivisors_eq _ ▸ hr)

end Erdos1160.SeedFifteen
