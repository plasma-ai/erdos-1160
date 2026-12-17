module

public import Erdos1160.CumulativeFourteenStructuralResidual
public import Erdos1160.SeedFourteenPrimeTransferEnvelope
public import Erdos1160.CumulativeThirteen
public import Erdos1160.Order12288Count
public import Erdos1160.TernaryCenterRecurrence
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.SeedThirteenTransferRows
import Erdos1160.PrimeTransferSplitCount

/-! # A finite solvability and prime-transfer sieve for larger dyadic intervals -/

public section

open Finset

namespace Erdos1160.FiniteRange

noncomputable def solvableCost (m n : ℕ) : ℕ := solvableChiefCountTable refinedChiefActionCount m n

private theorem solvable_le {m n : ℕ} (hn : 0 < n) (hm : n ≤ 2 ^ m) :
    gWith (fun G => Group.IsSolvable G) n ≤ solvableCost m n :=
  gWith_solvable_le_chief_count_table _ gWith_solvable_le_sum_refined_chief_factors m n hn hm

private theorem nonsolvable_eq_zero {n : ℕ} (hn : 0 < n) (h : ¬ SeedFourteen.remainingNonsolvable n) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  by_cases he : Even n
  · apply SeedThirteen.zero_of_transferCertificate hn
    exact Classical.byContradiction (fun hh => h ⟨he, hh⟩)
  · exact gWith_nonsolvable_eq_zero_of_odd_order (Nat.not_even_iff_odd.mp he)

/-- Earlier counts cover every positive cofactor below 8192, including the preceding dyadic order. -/
def precedingCap (q : ℕ) : ℕ :=
  if q = 4096 then 990735993348860970138558416725999616 else SeedFourteen.precedingCofactorCap q

private theorem preceding_le {q : ℕ} (hq : 0 < q) (hhi : q < 8192) : g q ≤ precedingCap q := by
  unfold precedingCap
  split
  · rename_i he
    subst q
    have hh := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 12) (by decide)
    change 2 * g 4096 ≤ g 12288 at hh
    have hc := order12288_count_le
    omega
  · exact SeedFourteen.g_le_precedingCofactorCap hq hhi (by assumption) SeedThirteen.residual_sum_le_of_final_simple_counts

/-- Three pure ternary orders have explicit bounds from the same index-three recurrence. -/
def ternaryBound (n : ℕ) : Option ℕ :=
  if n = 19683 then some (2 ^ 135) else if n = 59049 then some (2 ^ 194) else
    if n = 177147 then some (2 ^ 269) else none

private theorem g_le_of_ternaryBound {n t : ℕ} (ht : ternaryBound n = some t) : g n ≤ t := by
  obtain ⟨h₉, h₁₀, h₁₁⟩ := TernaryCenter.finite_pure_ternary_bounds
  unfold ternaryBound at ht
  split at ht
  · subst n
    exact Option.some.inj ht ▸ h₉
  split at ht
  · subst n
    exact Option.some.inj ht ▸ h₁₀
  split at ht
  · subst n
    exact Option.some.inj ht ▸ h₁₁
  · contradiction

def transferFactor (p q : ℕ) : ℕ :=
  q + max 1 (∏ r ∈ q.primeFactors, sylowLinearBound p r (q.factorization r))

/-- Sylow's alternatives give either a normal prime subgroup or a normal complement with an affordable action. -/
@[expose] def HasAffordableTransfer (m n cap : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, let q := n / p
    p.Coprime q ∧ (∀ d ∈ q.divisors, d ≡ 1 [MOD p] → d = 1 ∨ (p * (q / d)).Coprime (p - 1)) ∧
      ((q < 8192 ∧ transferFactor p q * precedingCap q ≤ cap) ∨
        (¬ SeedFourteen.remainingNonsolvable q ∧ transferFactor p q * solvableCost m q ≤ cap) ∨
        (ternaryBound q).any (fun t => decide (transferFactor p q * t ≤ cap)))

noncomputable instance (m n cap : ℕ) : Decidable (HasAffordableTransfer m n cap) := by
  unfold HasAffordableTransfer
  infer_instance

theorem g_le_of_affordable_transfer {m n cap : ℕ} (hm : n ≤ 2 ^ m) (h : HasAffordableTransfer m n cap) : g n ≤ cap := by
  obtain ⟨p, hp, hc, hctrl, hcost⟩ := h
  let q := n / p
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have he : p * q = n := Nat.mul_div_cancel' hd
  have hn := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hd) hp'.pos
  let : Fact p.Prime := ⟨hp'⟩
  let B := max 1 (∏ r ∈ q.primeFactors, sylowLinearBound p r (q.factorization r))
  have hfull : g n ≤ transferFactor p q * g q := by
    rw [← he]
    apply g_prime_mul_le_of_sylow_transfer_aut_bound hp' hq hc (B := B)
    · intro d hdvd hcong
      exact hctrl d.val (Nat.mem_divisors.mpr ⟨hdvd, hq.ne'⟩) hcong
    · exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
    · intro N hN S
      have hh := card_sylow_mulAut_le_prod_linear_of_not_dvd_card (p := p) (G := N)
        (by rw [hN]; exact hp'.coprime_iff_not_dvd.mp hc) S
      rw [hN] at hh
      exact hh.trans (le_max_right ..)
  rcases hcost with ⟨hhi, hz⟩ | ⟨hns, hz⟩ | ht
  · exact hfull.trans ((Nat.mul_le_mul_left _ (preceding_le hq hhi)).trans hz)
  · have hs : g q ≤ solvableCost m q := by
      rw [g_eq_solvable_add_nonsolvable, nonsolvable_eq_zero hq hns, add_zero]
      exact solvable_le hq ((Nat.div_le_self ..).trans hm)
    exact hfull.trans ((Nat.mul_le_mul_left _ hs).trans hz)
  · change (ternaryBound q).any _ = true at ht
    cases he : ternaryBound q with
    | none => simp [he] at ht
    | some t =>
      have hz : transferFactor p q * t ≤ cap := by simpa [he] using ht
      exact hfull.trans ((Nat.mul_le_mul_left _ (g_le_of_ternaryBound he)).trans hz)

/-- After ternary and transfer bounds, charge solvable classes on expensive rows and nonsolvable classes on surviving simple-divisor orders. -/
noncomputable def remainder (m cap n : ℕ) : ℕ :=
  if let some t := ternaryBound n then t - cap else if HasAffordableTransfer m n cap then 0 else
    (if cap < solvableCost m n then gWith (fun G => Group.IsSolvable G) n else 0) +
    (if SeedFourteen.remainingNonsolvable n then gWith (fun G => ¬ Group.IsSolvable G) n else 0)

theorem g_le_cap_add_remainder {m n : ℕ} (cap : ℕ) (hn : 0 < n) (hm : n ≤ 2 ^ m) :
    g n ≤ cap + remainder m cap n := by
  unfold remainder
  split
  next t ht => have := g_le_of_ternaryBound ht; omega
  next =>
    split
    · simpa only [add_zero] using g_le_of_affordable_transfer hm (by assumption)
    · rw [g_eq_solvable_add_nonsolvable]
      have hs := solvable_le hn hm
      by_cases hns : SeedFourteen.remainingNonsolvable n
      · rw [ite_eq_left hns]
        split <;> omega
      · rw [ite_eq_right hns, nonsolvable_eq_zero hn hns]
        split <;> omega

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.g_le_cap_add_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.g_le_cap_add_remainder
