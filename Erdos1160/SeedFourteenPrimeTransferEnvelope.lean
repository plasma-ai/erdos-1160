module

public import Erdos1160.CumulativeFourteenPrimeResidual
public import Erdos1160.SeedFourteenPrimePowerCofactorRows
import all Erdos1160.CumulativeThirteenPrimeResidual
import Erdos1160.PrimeTransferSplitCount

public section

open Finset

namespace Erdos1160.SeedFourteen

def precedingCofactorCap (q : ℕ) : ℕ :=
  if q < 2048 then if q = 1024 then 2 ^ 60 else 1688921252814511
  else 9626303488618167820631083502

/-- Each cofactor below 8192 except 4096 is bounded by earlier class counts. -/
theorem g_le_precedingCofactorCap {q : ℕ} (hq : 0 < q) (hhi : q < 8192) (hne : q ≠ 4096)
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042) :
    g q ≤ precedingCofactorCap q := by
  unfold precedingCofactorCap
  split_ifs with hs he
  · subst q
    exact order1024_classes_le_two_pow60
  · have ha := two_mul_cumulativeWithoutPredecessor_le_nonpower (m := 11) (by decide)
    have hb := SeedThirteen.lower_nonpowers
    change (∑ n ∈ Ico 1 (2 ^ 11) with oddPart n ≠ 1, g n) ≤ _ at hb
    have hbudget : cumulativeWithoutPredecessor 11 ≤ 1688921252814511 := by omega
    have hm : q ∈ (Ico 1 (2 ^ 11)).erase (2 ^ 10) := mem_erase.mpr ⟨he, mem_Ico.mpr ⟨hq, hs⟩⟩
    exact (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hm).trans hbudget
  · have hsum := SeedThirteen.partition_cap SeedThirteen.residual_subset_upper SeedThirteen.regular_sum hprev
    have hpoint {n : ℕ} (lo : 4097 ≤ n) (hi : n < 8192) : g n ≤ 9626303488618167820631083502 :=
      (single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
        (show n ∈ SeedThirteen.upper from mem_Ico.mpr ⟨lo, hi⟩)).trans hsum
    by_cases he : q = 2048
    · subst q
      have hm := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 11) (by decide)
      change 2 * g 2048 ≤ g 6144 at hm
      have hl := hpoint (n := 6144) (by decide) (by decide)
      omega
    · by_cases hq' : 4096 < q
      · exact hpoint (by omega) hhi
      · exact (g_le_g_two_mul q).trans (hpoint (by omega) (by omega))

/-- A Sylow normalizer certificate and a linear automorphism bound suffice for a full row. -/
theorem g_prime_mul_le_precedingCofactorCap {p m B : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hhi : m < 8192) (hne : m ≠ 4096) (hcop : p.Coprime m)
    (hctrl : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] →
      d.val = 1 ∨ (p * (m / d.val)).Coprime (p - 1))
    (hB : 0 < B) (hlinear : (∏ q ∈ m.primeFactors, sylowLinearBound p q (m.factorization q)) ≤ B)
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042) :
    g (p * m) ≤ (m + B) * precedingCofactorCap m := by
  let transferEnvelopePrime : Fact p.Prime := ⟨hp⟩
  refine (g_prime_mul_le_of_sylow_transfer_aut_bound hp hm hcop hctrl hB ?_).trans
    (Nat.mul_le_mul_left _ (g_le_precedingCofactorCap hm hhi hne hprev))
  intro N hN S
  have h := card_sylow_mulAut_le_prod_linear_of_not_dvd_card (p := p) (G := N)
    (by rw [hN]; exact hp.coprime_iff_not_dvd.mp hcop) S
  rw [hN] at h
  exact h.trans hlinear

end Erdos1160.SeedFourteen
